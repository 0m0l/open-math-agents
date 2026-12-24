import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @joshuaburkhart
-- H3 := ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →     (∀ v, C.degree v ≤ 6) →     (∀ I : Finset (Fin 17), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 17))) →     (∀ i j : Fin 17, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →     (∀ i j : Fin 17, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →     (∀ S T : Finset (Fin 17), S.card = 6 → T.card = 5 → Disjoint S T →       C.IsIndepSet (S : Set (Fin 17)) → ¬ C.IsIndepSet (T : Set (Fin 17))) →     ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →       (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-! A finite covering argument. A labelled part of a triangle-free graph on 17 vertices is extended
by one vertex with neighbourhood S; inside S all old edges must be absent. For every template and
every S a checked instruction either embeds the nine-vertex graph into the complement, or exhibits
7 pairwise non-adjacent vertices (excluded by hypothesis), or an independent 6-set together with a disjoint independent 5-set (excluded by hypothesis:
an instruction of this kind lists the eleven labels) or maps all remaining edges into a
template with one more label. A relabelling of a template that keeps its edges carries covered
neighbourhoods to covered neighbourhoods, so each template lists generators of such relabellings and
only one neighbourhood per orbit needs an instruction. The covering framework follows the merged proof
of `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2`. The search starts from the
10 labels the hypotheses describe (6 and 4, each independent). -/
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

-- Either the graph embeds in the complement, or an excluded configuration appears: q%32 pairwise
-- non-adjacent vertices, or the graph q/1024 on q/32%32 vertices (here: an independent 6-set and a
-- disjoint independent 5-set; edges are allowed only between the two).
private def Done {N : Nat} (n pattern q : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  Found n pattern C ∨ Found (q%32) 0 C ∨ Found (q/32%32) (q/1024) C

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
    if w.testBit 1 then
      if w.testBit 2 then closes (q/32%32) (q/1024) k host lo hi (w >>> 3)
      else closes (q%32) 0 k host lo hi (w >>> 3)
    else closes n pattern k host lo hi (w >>> 2)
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
    · split at pass
      · exact Or.inr (Or.inr (closes_sound pass C l cover))
      · exact Or.inr (Or.inl (closes_sound pass C l cover))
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
theorem level17 : ∀ h∈hosts17, Good 17 9 P 0xf81f03e07c0f81f0167 17 h := by
  simp [hosts17]

abbrev t16_0 : Nat := 0x2468064582150147004fc182602a1438043cd810838121c28b8078801e107820
abbrev c16_0 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_0 hosts17
def b16_0_0 := c16_0 10 0x5004060f0143c04810480401410021404218087c0809 0xefbf9d9c410007b0bfd931849008572efe31e7826ffbc00200145923039f8222e8b6e0fc410043fcf7f515c00304a011ccf1a12ab (by decide +kernel)
theorem h16_0 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_0 := growS level17 (certifyS [(0xfed9c8b7a6324150,0xef9876dcba012345),(0xeaf6c5d4b3729180,0x6a453e102fcdb798)] 1 b16_0_0)
abbrev t16_1 : Nat := 0x3448064582158107004fc182602a1438043cc83003c121c28b8078801e107820
abbrev c16_1 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_1 hosts17
def b16_1_0 := c16_1 12 0x5820c00851458c14010143c01816038c014101084100900126021f 0x2117ae0303e167fbcf88020861f701af8c59dfff3f1083cba02d1d4e2b80b3d494090af177c937c8a1665d7c40008bffebbde08637f620c7fe1ee006b8aa011cd01a1eab (by decide +kernel)
theorem h16_1 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_1 := growS level17 (certifyS [(0xdb9643f1,0x1ebcda68795342f0),(0xeaf9c5b4d3726180,0x9a354ef021cbd768)] 1 b16_1_0)
abbrev t16_2 : Nat := 0x3448074482158107004fc083602a5038043cc83003c121c28b8078801e103c20
abbrev c16_2 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_2 hosts17
def b16_2_0 := c16_2 9 0x12010107c042108024852b6038c0485008440285 0x3171ed734214680010f63620f2dc1540057f9f67857e1d6c0257e2ac6940349009efff5c01386167fe209bf810aa011ca81bccab (by decide +kernel)
theorem h16_2 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_2 := growS level17 (certifyS [(0xda97e421,0xf4acbd78965e3120),(0xba76e3f2,0x23dcab986754ef10),(0xfed9c8b7a6324150,0xef9876dcba012345),(0xeaf9c5b4d3726180,0x9a354ef021cbd768)] 1 b16_2_0)
abbrev t16_3 : Nat := 0x283400579281214c804b00d3202e1033242c5c2083c0c5081a90d2804f006d00
abbrev c16_3 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_3 hosts17
def b16_3_0 := c16_3 6 0x1083c02110204400ef100840221 0x401bdd06b0000217405165ff137bb1042c8000029bfb18520190c579c4ab (by decide +kernel)
theorem h16_3 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_3 := growS level17 (certifyS [(0xfcb86453,0xcedf8a9b74365210),(0xead9c5f37210,0x3a95bed826c4f701),(0x9786b4d2a1e0,0xf02c4176985b3dae),(0xdaf6b5c483e29170,0x62a45d130fbc8e97)] 1 b16_3_0)
abbrev t16_4 : Nat := 0x56088864024d8115401b80c3a032106a043c651043811ac0a98070820f043c20
abbrev c16_4 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_4 hosts17
def b16_4_0 := c16_4 3 0x1006f008c46031 0x3d62a095ae458cce7fec3c17bc216622a54c22ccac (by decide +kernel)
theorem h16_4 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_4 := growS level17 (certifyS [(0xdc98f643,0x6ecdba897f534210),(0xdbe94261,0xf9bcdae871523460),(0xca876241,0xfedabc9782513640),(0xf896a5e1,0x81dcb56f79a432e0),(0xc9d85210,0xfe89bacd76243501)] 3 b16_4_0)
abbrev t16_5 : Nat := 0x25441e108213410d4047c083602c9032043c883803c161c012c29a802d083c20
abbrev c16_5 := certify 9 P 0xf81f03e07c0f81f0167 16 t16_5 hosts17
def b16_5_0 := c16_5 4 0x11004011f005040295 0x131b2a2735915cfeb1ddb8a016ffea37b188a013ce53388ab (by decide +kernel)
theorem h16_5 : Good 17 9 P 0xf81f03e07c0f81f0167 16 t16_5 := growS level17 (certifyS [(0xdcba987643f2e1,0x21cdab8967534fe0),(0xfedbc896534210,0xefb8da6c79325401),(0xfde7b5a4c3928160,0xd7f35421e0bac986)] 2 b16_5_0)
def hosts16 : List Nat := [t16_0,t16_1,t16_2,t16_3,t16_4,t16_5]
theorem level16 : ∀ h∈hosts16, Good 17 9 P 0xf81f03e07c0f81f0167 16 h := by
  intro h hh
  simp only [hosts16,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16_0
  · exact h16_1
  · exact h16_2
  · exact h16_3
  · exact h16_4
  · exact h16_5

abbrev t15_0 : Nat := 0x6e02170345004f02c33428103a043c5c10438121c04b8078806d003c20
abbrev c15_0 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_0 hosts16
def b15_0_0 := c15_0 15 0x504400a0241070781c3c220204a104108246c03360211003d8402402de0085 0x44441bc4cd005f4fa796545972eb43335e1dc00000340498ed84ce622854490c384909eedf60fff0e1e8e88bbfd30a5479d0af72e10c374001b0e19a32d11d00004a0c92ae46a3 (by decide +kernel)
theorem h15_0 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_0 := growS level16 (certifyS [(0xca8721,0xedabc9786543120),(0xe9d653a2c1b0,0x96102e87d345acb)] 1 b15_0_0)
abbrev t15_1 : Nat := 0x45c02560145004f40832029103a043c782003c061814b8078802d001e10
abbrev c15_1 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_1 hosts16
def b15_1_0 := c15_1 30 0x2941786077a01c008600821241080280604081210e340208808480d6185302208804402b600450899804dc08420231005ba004410424011015080984201200df 0x288887ff88085d4f10ee595d52eb46b022508f88cb70c3d7dbd24140932006d38e1243683f007b00de78e208611c000c800190d1f8e01ef261fde1dc1b40297aba1286f3ba30f59e7a14fb497116114b81605b80036000beff8000d4000ceec7338397c104310392903d5efffa0dfed8a14308a4d406b0e4280df26aa4 (by decide +kernel)
theorem h15_1 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_1 := grow level16 b15_1_0
abbrev t15_2 : Nat := 0x51c0216014d004f40c320295022043c1c3003c060c15a8078802d001e10
abbrev c15_2 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_2 hosts16
def b15_2_0 := c15_2 5 0x451869808440813018f 0xec675f96814cbe1dc1dae8096aefdd08767dbad54a8960cbc6fe4a3 (by decide +kernel)
theorem h15_2 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_2 := growS level16 (certifyS [(0xcbead574628130,0xa5bce9142d70683),(0xecd9b7a6325140,0xc9e76d8ba102354)] 3 b15_2_0)
abbrev t15_3 : Nat := 0x26602170345004f02c37408103a043c5c10418121c00b8078806d003c20
abbrev c15_3 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_3 hosts16
def b15_3_0 := c15_3 9 0x70f02308208400f61009008f80844220a016f 0x2dd1d6987127fff6f807a01a25a3623a000dcf72b44390000ea0cef210f7fffd87808a0c93ee46a3 (by decide +kernel)
theorem h15_3 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_3 := growS level16 (certifyS [(0xdb9643,0xebcda6879534210),(0xed5460,0xdecba9870453216),(0xca8721,0xedabc9786543120),(0xb9d6a2c1e0,0x6192b87d543ace)] 2 b15_3_0)
abbrev t15_4 : Nat := 0x52402160145004f40c32029501a043c1c3042c221c10b8078802d201e10
abbrev c15_4 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_4 hosts16
def b15_4_0 := c15_4 17 0x8707c09390407805640050120808874c064a4b0804906061236091f010881085061e0821 0x209dcfeb1300b72cc904bc6bd2fbfed904c41578d0e90fd2f2a470ef3b52981c950b5384117507b90788a48565fb01241b63c84c12ca836eb03fb1c26841e95ffbda0f7822a6a1ccef00086ee3af86571263c48d920a4 (by decide +kernel)
theorem h15_4 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_4 := growS level16 (certifyS [(0xb4d38271,0xe3c4a92165bd870),(0xecb7a64150,0xcde7698ba013245)] 1 b15_4_0)
abbrev t15_5 : Nat := 0x52602150147004f42c1242a5018043c1c3042c121c20b8078805a103c20
abbrev c15_5 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_5 hosts16
def b15_5_0 := c15_5 29 0xd173861c10054c1602812084d818d6186200902209100440232e034002884050a560181041082c3e00120421024d820240422013b4008800fc00921085 0x77320fccbcc0bb156a08ad07a5df03e332c229d178da841ef627f2883451b26c445f66ab72a11c88bfdc376735986208050a57900206b51211ca045616ac58b11da1feae508aa15fb4dc23802021e3a91fc1ef0135401d80003eeebc4302127d50987288a631d85600064a9f8600ed0594272f8ec2b6000e85a4fea008e106d4e4aa3 (by decide +kernel)
theorem h15_5 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_5 := growS level16 (certifyS [(165,0xedcb59876a43210)] 1 b15_5_0)
abbrev t15_6 : Nat := 0x64402150147004f4183602a1438043c583003c121c20b8078801e103c20
abbrev c15_6 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_6 hosts16
def b15_6_0 := c15_6 30 0x903e043704180a04a186400920089c18c82820439d40c69a20050e0e20050789e142d10120421030f8247c201b20e34008e038c00920485003c02404bd000a0185 0x1104b6516892cce84dd0860001d98be1a43b1d0d970dc7f7b85a1e7e2e03dff154ebf11e92cbfb0eda003b9111b13423c3301700f6b02a6d3b0483d41042a30438283f983b80180526c90dc43d02c78d7f8928026f75e4364459e044883b0cfddbc1e92fe40b42c9adbc512fef7c14a7b63806e0044002a0dc704aea3 (by decide +kernel)
theorem h15_6 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_6 := growS level16 (certifyS [(0xeda460,0xdecb498705a3216)] 1 b15_6_0)
abbrev t15_7 : Nat := 0x64506150147004f6182602a1438043c583003c121c20b8078801e107820
abbrev c15_7 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_7 hosts16
def b15_7_0 := c15_7 36 0xb998ee60d9f601e0e78430240f082dc1060281306190024830240e3a8319001411020085101090504074750401110a0ab83d0a570101041080884063e10099861a0105202200bf02208012410ee0421 0x1000000000000000042fedc7f43ae6e148cc18a320fccccc0bf155321ec67a5dd5354c0727689a90f1240003a2e0dc2dddd37243b5dcb852fb50056323d9683dfec65e2311de0dee01ce91a25439fdfe200de79a5a86bcc661861fcbf9d30d616ff18c88b852a9e9845339c71ea0920000ff1e5cf60f69ef01f0ec0c4014df10510d5b57486e08b9487ff07619aa0e68124df96b887a341c2a9823f4b784eaab6950e502008c072d4308a4 (by decide +kernel)
theorem h15_7 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_7 := grow level16 b15_7_0
abbrev t15_8 : Nat := 0x344842164105004f40832029103a043c483003c021c14b8038802d001e10
abbrev c15_8 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_8 hosts16
def b15_8_0 := c15_8 15 0x9527f2013e40eb00c092c2d0e0e12110802906ac0542413b08048050600be0845 0x800c95780002d860603fbbe1566664b91108573330b44d5785b44443fc40042ea7f1d1274c0977b35f3374471256ec8c09300508539a7821ca00011febeb71111785e5ae1c8700080288e0487ccb2a3 (by decide +kernel)
theorem h15_8 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_8 := growS level16 (certifyS [(0xca8721,0xedabc9786543120),(0xeba2c1d0,0xb01e29876543acd),(0xdb9643e0,0xbcda687953421e)] 1 b15_8_0)
abbrev t15_9 : Nat := 0x70506150147004f60c2602a5038043c1c3003c121c20b8078801e107820
abbrev c15_9 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_9 hosts16
def b15_9_0 := c15_9 21 0xf0740029e10ec106708322409428c800a0881004288084402202110110cc30c037610090220824dc08421437 0x2407f9088a805d088876eedf02ec57c6bac555977810e14e000defff2001d81e555074497837b8073a468950e7f7f880379e29641a85725905825ea6e574399146780a228d2444738490bef4ce511c5e54ee1c93b8f5a1de009c3c930b40714c9e2a4 (by decide +kernel)
theorem h15_9 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_9 := growS level16 (certifyS [(0xda97e42160,0x4acbd78905e3126)] 1 b15_9_0)
abbrev t15_10 : Nat := 0x74402150147004f4083602a5038043c583003c121c20b8078801e103c20
abbrev c15_10 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_10 hosts16
def b15_10_0 := c15_10 33 0x140bce4a87970040140843828b012098405a0c6f04301409c20e81864181200890216c0c6b0c32c29911040983240509008346c0282852b080481604161f20e3c071880840093063f 0x10f4443bbbc530ecb42f7cc1dc3f9ad8560e1435ba46a82016e5974e6a809a5f104d0d0b09268b423c3d963800c3b3ec012933ae49e21a410c219c1a40121d91ec7686f01d0056000643cf3a787becce0d26238adf7920f600108e92d7ad0ef52ef69c04736a78241eb13600e1d903d1aee8490e534361e800c2140b69de39e0fdeec005c88bb8000003d01207c8fe905a12b71a618961ec71c4ea3 (by decide +kernel)
theorem h15_10 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_10 := growS level16 (certifyS [(0xda97e421,0x4acbd78965e3120)] 1 b15_10_0)
abbrev t15_11 : Nat := 0x330391014d004f00c3202e3022242c1c3043c0604c1a901a904f007c00
abbrev c15_11 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_11 hosts16
def b15_11_0 := c15_11 22 0x11ab7e000710204d890d10026a03152190404b4870d0302938a04410a202110387805052266083100c084405016e1005 0x7a9b89f1fdad3a3dc0ef10e70000059967f4216e8a97c69b8213c4767ff00072c51fbe0e43845dda824c46fbfe841b33f629422d25a04b0f6f52668e20987760b40b7deec424dad598b07f00800a5c2d6910a2482803effc50a5508be0cd79e0050ed00008e41ad502aa4 (by decide +kernel)
theorem h15_11 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_11 := growS level16 (certifyS [(50,0xedcba9876542310),(0xb9a8c7d650,0xe6798bacd043215)] 1 b15_11_0)
abbrev t15_12 : Nat := 0x350391014d004f00c3202e3022242c1c3043c0604a1a905a800f107c00
abbrev c15_12 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_12 hosts16
def b15_12_0 := c15_12 23 0x2356f3078066a0310808220450434a43140482124b8860a110204821840aaf05330110c20440e1e11010240806bd2409700291 0x3b36f1dd67296ce69851dffff0dc08fc0ad7c418a1c845bd6a9c49d24f4481ed760f7039a03682b45e7da60824a605e1be6c12e54114f75c86620cb90683441d360a31f11d7c0f4437c0a7e78725ea6346105c38cc3b024e7fe190d7856df087b43bcc2d0f1b6b1711c0e6b082ca4 (by decide +kernel)
theorem h15_12 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_12 := growS level16 (certifyS [(0xb9a8c7d650,0xe6798bacd043215)] 1 b15_12_0)
abbrev t15_13 : Nat := 0x370294014c004f00c7202b103324281c3043c061481a907c004f004f00
abbrev c15_13 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_13 hosts16
def b15_13_0 := c15_13 27 0x11006680700411010c740dc10650c3090082204090204411701880450a66073308028a014053e018100a080a05023e82012008a004482024021 0x52ab487699c4ba121d9231062295ee87a5ce172076295eb853124387ff807b60018003de0ff000dcc799aeb88bfcf0254dc15b90ffda3814ab4f987b025af8028007e4b28ae3823fa50f9b911603c00a4e2490056f3a085a07b00a519c07a1c8000097b983bfc3bc2d1c0afe7904e0586eca8a3 (by decide +kernel)
theorem h15_13 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_13 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_13_0)
abbrev t15_14 : Nat := 0xb60391014d004f00c7202e302264081c30434160481a905e004f003c20
abbrev c15_14 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_14 hosts16
def b15_14_0 := c15_14 28 0x606590044880368031e0188b0c4022200909008220400c30041032d82c1c04420a472002e04ce0012080900a082084073700110408800fd000a0085 0x6802b4b095c83d562e242822f0fff00394493807043a000e8002f7f89babc23806fe76a21a0b2914708eeab825c97cfb1222d9d9b3787fce2c857b0c74e1bf26b215d180aa9b11559210d420895f815800c2126d3e4c3bf7082ccf0935515a3c3dd1eaec0dcbe14140ec000c8000740306eac8a4 (by decide +kernel)
theorem h15_14 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_14 := grow level16 b15_14_0
abbrev t15_15 : Nat := 0x571291214c004f00d3202e1033242c5c2003c065081a905a804f006d00
abbrev c15_15 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_15 hosts16
def b15_15_0 := c15_15 22 0x2ffa171aeab0c9701a110480220181242782044200a040500308056c027604090108880642012009f00d7a001402de0221 0x7c0f9fc35e015efe087e5fa7b5424e5400bea56feb7e8f99748b71fa7789ad00168076954fed876168a85752307548451dff09f9840060ec3c61ac34478f3309f0006ce31a14ebfc400d640cc2735c68521ff7c640238000212edffd0dc00004a086af84ca3 (by decide +kernel)
theorem h15_15 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_15 := growS level16 (certifyS [(0x9786b4d2a1e0,0x2c4176985b3dae)] 1 b15_15_0)
abbrev t15_16 : Nat := 0x10930294414c004f00c7202b103364281c3003c461481a903c204f004f00
abbrev c15_16 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_16 hosts16
def b15_16_0 := c15_16 16 0x9fc528c2022210102408501500832e0305a9891450a4611018099814cc04420821 0x32cc0320d49d2fef90f5807fc6284a0e544ee5fe44720a64e83b83509bde11c3e32f5ac249a0c9480849e0fd600df39ffdd808a80036927ed803d7fe802bce3202beb191101ec46f03d20a5 (by decide +kernel)
theorem h15_16 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_16 := growS level16 (certifyS [(16,0xedcba9876543201),(0xeab8c65342,0xad68e9b7c325410)] 1 b15_16_0)
abbrev t15_17 : Nat := 0x7050391014d004f40c2602a7022242c1c3003c1204e1a9058900f107820
abbrev c15_17 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_17 hosts16
def b15_17_0 := c15_17 18 0x104380b302408f80c8802021100288390c820a02210030805050802100908808102603561837 0x1dab704b5b5097f997f312847c4e4a85c11e0001081383fd2ff3991058fe7001cfb88b25c41ff1dfc2422cf300294818080726cd14915096a01f980e50ad6b0cc3800f007ad37969c3d12bbff5411c072de314a4 (by decide +kernel)
theorem h15_17 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_17 := growS level16 (certifyS [(0xb8e694d352c0,0x6308a4b7e29d51c)] 1 b15_17_0)
abbrev t15_18 : Nat := 0x7440391014d004f4083602a7022242c583003c1204e1a9058900f103c20
abbrev c15_18 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_18 hosts16
def b15_18_0 := c15_18 14 0x381160881a7a8346428d23468c937001088050404a2031f08028228409020085 0x231103332fd0b715559fdcd925d70341c4a11cb0389a220d8160e89115ab527e7a24ffefbf6441270258f811c3c65a73624b6182ee4c49df9bc607203c8be0964ca1b034a4 (by decide +kernel)
theorem h15_18 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_18 := growS level16 (certifyS [(0xd8e795c46310,0x784ba5de39c6201),(0xd9c68543b271e0,0x962ad51c834b7e)] 1 b15_18_0)
abbrev t15_19 : Nat := 0x1541291214c004f00c3202e5023242c5c2003d0602a1a905a800f102d00
abbrev c15_19 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_19 hosts16
def b15_19_0 := c15_19 16 0x1004a426c050208811e0190c3f0146018108028101410e20409080480884015e003f 0xf784c5a91174b4b4a708b58e4300045cb4c052470ba82c0979c68fea823b53acdb841e3d7c41d11c77fc27982e5f83b343d0661ea22120b0f413de6a1cbba184e807d0a621a5decaa4 (by decide +kernel)
theorem h15_19 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_19 := growS level16 (certifyS [(0xd786c59342b1a0,0xe751036d8c294ba)] 1 b15_19_0)
abbrev t15_20 : Nat := 0x16c002154107004f4107602a1438403c483003c121c20b803c801e103c20
abbrev c15_20 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_20 hosts16
def b15_20_0 := c15_20 24 0x4289224201222898140e828cd5865ac300c0b418de0867063070b88054a00a0b0f04428808400920421022082086025e8005 0xcb388ca9c28cbf60fd84d086871d9a6087f6dc290e6f8538e1c98c924b311780000007aa004b8077b335081b9f60094758e7c372852fdfac4b0000234331ea9e22afa2eac988ef808957445d6416e01ecffd00b443f5c4ca2485513b5208e5542c0077f283b4f8450000420dd1ae46a3 (by decide +kernel)
theorem h15_20 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_20 := growS level16 (certifyS [(202,0xedabc9876543210),(0xe875946320,0x8dcba4e53796012)] 1 b15_20_0)
abbrev t15_21 : Nat := 0x5141291214c004f40c3202e5023242c1c3003c0604a1a905a800f102d00
abbrev c15_21 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_21 hosts16
def b15_21_0 := c15_21 23 0x242cc10130b072523900841102082110028d90c0283813308028101500760409080480884015e401101088067c05020149 0x1a1bc285e4415d210eadeb00aa00200575306f2f32952facc21710f6b97c27fa3edbb611de6bfa0c88bab2c5b1a23d07e6bc6c4982f3386d8923bfe13d0c0d6307f4ba5857f7fc25077970873dffc25015793f889295fe138b680040f7bf500ac0e50e06a09cae58ca3 (by decide +kernel)
theorem h15_21 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_21 := growS level16 (certifyS [(0xb4d2e0,0x2c4a98765b3d1e)] 1 b15_21_0)
abbrev t15_22 : Nat := 0x30434294410c004f00c7202b103324284c3003c421481a903c204f004f00
abbrev c15_22 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_22 hosts16
def b15_22_0 := c15_22 29 0x194b7d8684184804400a3c031701c830c42024401044086016800204410399c0405100a04054167900448042823f00a0806bc05020061202f8203500220091 0x17aa6f1932eebc6ff02be00c001f8b4486d621ce7e0cc221b40000039238cc0f443d3a112c111dc38bf61ca5ec90d841c9affa83bfb77c6eb11cf81faa020fd3004a011400f2d2a332082bdd642d3d24017784b8a03c01af5f010b52b99410ed20ca786b9b380435480402ba3026d0dfeef7106b000047f400f804704e058ae68ca3 (by decide +kernel)
theorem h15_22 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_22 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_22_0)
abbrev t15_23 : Nat := 0x18a202164111404d00c32029102e441c0c30434030c00b80298065001e00
abbrev c15_23 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_23 hosts16
def b15_23_0 := c15_23 18 0x21a068703258183c0c220244010900c24cc400a81a780408088402de0421044084024100a038f 0x888000000051e0000000013e20000000014f778000000057088800000005bddde00000015dd33ac59cd4e5f12cf3c9711c16c180142480003e00c0fffee350d6502bc3349348450fe8303316d31040ffe40508788a0ac5e86ea3 (by decide +kernel)
theorem h15_23 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_23 := growS level16 (certifyS [(0xd9b7a6325140,0xe9c76d8ba102354)] 1 b15_23_0)
abbrev t15_24 : Nat := 0x24345281214c004f40c3202e1033242c1c3043c041481a905a800f002d00
abbrev c15_24 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_24 hosts16
def b15_24_0 := c15_24 14 0xc2800522008f80c0442024f014080844080a10b30802a026c2012003f 0x1df017f00000b32ccd6c296e32fe6a049bc11496120b1012f5078274000ec0019f2fb51c822e4cd1a12117d90ddeec47100138d211ce24c7487a6d76f60e421a6bec8a4 (by decide +kernel)
theorem h15_24 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_24 := growS level16 (certifyS [(0xbad9c5e37210,0x395abd826c4e701)] 1 b15_24_0)
abbrev t15_25 : Nat := 0x4640215010d00474083202a1032043c4818438121c012c078800f003c20
abbrev c15_25 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_25 hosts16
def b15_25_0 := c15_25 18 0xa840001d2dc003fc01be020206818800e818c04c220091a19c4014240204410204b001521564021 0x2aaa5555f805589cbb554100b33202f5ef000b6aaa08a5dd805d4f1da369a6f2ed974ec9b08f34177fb0874f790a4213832220e117ea0c11707ace2820c488dac488f64622811041fddac310fd58a2cf88b9999453623a8690c61da69a36594a5 (by decide +kernel)
theorem h15_25 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_25 := growS level16 (certifyS [(0xdc9843,0xecdba8976534210),(0xea7594836120,0xadcbe4351798062)] 1 b15_25_0)
abbrev t15_26 : Nat := 0x8980216010d404700c32029103244240c3803c06141524238802d081e10
abbrev c15_26 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_26 hosts16
def b15_26_0 := c15_26 18 0x12ed5000181ca81c305e8136a0a7041091004620211211098e16d380200a048103878201405222125 0x3533a0ef32a166d8984a6ce125f9843ecd443b98c8e41ed7c005ff115ffbfdb5e24e65a6d3788e4b07f90764db2ee83dd00033a0832eac2ac1fa97bd0b5004c0a17f2c824c00980064d4f825f63a4b5ac8f6e1d8c19f (by decide +kernel)
theorem h15_26 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_26 := growS level16 (certifyS [(0xdc984310,0xecdba8976534201),(0xeac9d8b6524130,0xa896ecd7b210543)] 1 b15_26_0)
abbrev t15_27 : Nat := 0x144c12226111004f4083201d102e043c483021c112c24b804b802d101e20
abbrev c15_27 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_27 hosts16
def b15_27_0 := c15_27 27 0x6c5c6caa1785840bb6000a01de0c8faa0f5223b10040482498b08048102424028811040a910440422830f808080505001208310024841dc800a0431 0x21303b5ef50a62b40855e8a7e66d25dd3a9c2f5c8fd6778511112efb18905b9203cae8c7197fcb47f70eff645d7a88a96ad95a1fcf36976a21ee0e0690115004f2fdeb92424d2fa650d4b40a1fc22481d804e0168017f9f2829665a11e0fc00f7362cc0f092556ff78760026003f0a7ee74106a010084004e414da308a4 (by decide +kernel)
theorem h15_27 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_27 := growS level16 (certifyS [(50,0xedcba9876542310),(0xb7a65140,0xedc7698ba103254)] 1 b15_27_0)
abbrev t15_28 : Nat := 0x7040216010d004740c360295032043c0c3803c021c112c278802d081e10
abbrev c15_28 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_28 hosts16
def b15_28_0 := c15_28 29 0x1f7f0879c0c3c800a210100c0d083c044201a1c2138801424026b0301409c20d4146048110718804660c7100106408d0cc1042430f0014a0044200a4021 0x10edb90be346ae225c2843bbf7bc441748000018a4ccd61b76dcbed1d46d8764b1ec850868210e0f423b0998fa1d9bf521d04100134e7a717c4310abdd68431a7bfa5911d44218437c7bbe7c3b83ab852fc500574001d8d6ea590ff3948acb88ac25990c61caff703f8000236d2bd2338921d0c45f71267ed23f0ecc45bae1cc0ba0301da69b5c578a5 (by decide +kernel)
theorem h15_28 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_28 := growS level16 (certifyS [(0xdc984310,0xecdba8976534201)] 1 b15_28_0)
abbrev t15_29 : Nat := 0x7440216010d0047408360295032043c483803c021c112c278802d081e10
abbrev c15_29 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_29 hosts16
def b15_29_0 := c15_29 19 0x4c20e22563af10f7f43838088424020281384188604618620e31008cc18c424201a12008800a701c64021 0x8b6cb81eec9ae9bbd0effffb6cd3490003b80f6a4209817b46770fafa91eb07b52f8020b1901157a9bc6cc475108610dc8003b08f3838762bff1e1bd0007635ba9643fff90d61c22b4571b61d9d29fe580258712ec10f773601607a0040fa69b5c578a5 (by decide +kernel)
theorem h15_29 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_29 := growS level16 (certifyS [(0xda97e420,0x4acbd78965e3012),(0xdc984310,0xecdba8976534201)] 2 b15_29_0)
abbrev t15_30 : Nat := 0x28a84213010d404702c3242c103244140c38434121c052421a802d083c20
abbrev c15_30 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_30 hosts16
def b15_30_0 := c15_30 4 0x908047c04a20429 0x68ff4000eff33c39a22482a7ff9808e052907cca3 (by decide +kernel)
theorem h15_30 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_30 := growS level16 (certifyS [(0xeab9d65130,0xa6c9eb87d140253),(0xdae6b5748291,0x6ac5d124eb73890),(0xdbc896534210,0xeb8da6c79325401)] 3 b15_30_0)
abbrev t15_31 : Nat := 0x1e100213410d404740c3602c1032043c0c3803c161c012c21a802d083c20
abbrev c15_31 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_31 hosts16
def b15_31_0 := c15_31 17 0x1525bdc00c0c087d48460221c0518c18c081213010108a20040e0e012101878047c08820085 0xbfdb974f853e51e0b891dbef1208328740efc450000eb34a1e0397d34efe9093a807ec7623f3307743abe0820c3219ede1158727b1d84756eac2ba2a91543b53eac2b6c96df9d092d40bc30e64b01a9d4a4 (by decide +kernel)
theorem h15_31 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_31 := growS level16 (certifyS [(0xc9d8b7a6e34150,0x38976cdba01e245)] 1 b15_31_0)
abbrev t15_32 : Nat := 0x864024d0115401b00c32032106a043c651043811ac0298070820f043c20
abbrev c15_32 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_32 hosts16
def b15_32_0 := c15_32 9 0xa7dfd06f220027600df493e0e04248488404c24891 0x4fc800b51f163f95e87404e4104d228b68ee1c3fcd57bc002ccd587fde1f42d86f989cd8604bfaf4df40e2385b05f70f41a0e3fa624a4775892ca5 (by decide +kernel)
theorem h15_32 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_32 := growS level16 (certifyS [(0xdbe94261,0x9bcdae871523460),(0xc9d85210,0xe89bacd76243501),(0xca876241,0xedabc9782513640),(0xb5849371,0xedc5a3416b89270)] 3 b15_32_0)
abbrev t15_33 : Nat := 0x3c804216410d4047404720291032403c0c3803c021c112c23c802d081e10
abbrev c15_33 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_33 hosts16
def b15_33_0 := c15_33 12 0x90822041043007780d7a189c20124021098881c3c6022c00d 0x27b98e835fed98527c788067a9d1c041ff78562ae21dc1b19b3117f49043808ac24d7d6b097fa1581e1fb8a342508490f96fe6f0920cb9cfa4a3 (by decide +kernel)
theorem h15_33 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_33 := growS level16 (certifyS [(186,0xedcab9876543210),(226,0x2dcba9876543e10),(0xdc984310,0xecdba8976534201),(0xeb76a2c1d0,0xb01e29867543acd)] 1 b15_33_0)
abbrev t15_34 : Nat := 0x7010215010b00c740c6602a50340c380c3803c121c212c42d081e107820
abbrev c15_34 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_34 hosts16
def b15_34_0 := c15_34 29 0x10304805651c03c1d000a031f800288c062002003101c0e026c8012a42bc2158802620120821704188604614604811071e818d60c68801058dc187c024290e3 0x7bf741f37c93c82c10a5db71e837edc431985fde4222a013e3ffdc2280016c0000018b9dde54a36dcbfbabe5d1086b81642df55de90de94ffed820c011c41ef1bc22e49427907e0026007bd5cceb088e3c5f4508864001d0e5eeae1ee000dbf14015b3cfba787fda41deddc057689278c04654cd0f7087ff2029d445b3c3e1a622a7a9de374a5 (by decide +kernel)
theorem h15_34 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_34 := growS level16 (certifyS [(118,0xedcba9867543210),(0xdc984321,0xecdba8976534120)] 1 b15_34_0)
abbrev t15_35 : Nat := 0x415009b0345004f40ca103a103a24241c3003c163402f0058802f007820
abbrev c15_35 := certify 9 P 0xf81f03e07c0f81f0167 15 t15_35 hosts16
def b15_35_0 := c15_35 23 0x10015680662c3100884804400a04098381c00140a2e1101008f8050461f650d340208021604d601812080c004404220c41 0x6c8c2a96da325f756d94a411d7d90b43424b02d50b5d126d80ec5f0f288c47f6155aec22b37350ac88e54af53876800374dac856c001d655fc3fc22e5dd92439002236b95985124577c286a01da9c355b8c853dbc0021b8589a86708ef959a70e408d07522a4 (by decide +kernel)
theorem h15_35 : Good 17 9 P 0xf81f03e07c0f81f0167 15 t15_35 := growS level16 (certifyS [(152,0xedcba8976543210),(49,0xedcba9876541230)] 1 b15_35_0)
def hosts15 : List Nat := [t15_0,t15_1,t15_2,t15_3,t15_4,t15_5,t15_6,t15_7,t15_8,t15_9,t15_10,t15_11,t15_12,t15_13,t15_14,t15_15,t15_16,t15_17,t15_18,t15_19,t15_20,t15_21,t15_22,t15_23,t15_24,t15_25,t15_26,t15_27,t15_28,t15_29,t15_30,t15_31,t15_32,t15_33,t15_34,t15_35]
theorem level15 : ∀ h∈hosts15, Good 17 9 P 0xf81f03e07c0f81f0167 15 h := by
  intro h hh
  simp only [hosts15,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

abbrev t14_0 : Nat := 0x2150147004f01c3202a1438043c1c3003c121c20b8038801e103c20
abbrev c14_0 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_0 hosts15
def b14_0_0 := c14_0 68 0x7ea7687e853c8ebcfa8ec2aa8987c88ef03a8eef9a7b1d388ef03c8ff44c8189e47eb87e8f89cc5ee28063abb06359d801ca300372f4013f082904210d1708090211870b070ff0831281088101c84c54098fa60046819a01122108a15141182530155921ae0f26499d010f1317010d1b046902319911852b008344058130b398812f018509610150640b1703410b0f0149c0fb15414a6524d9144504c502cd 0x233c3c13bf5fbfec10661e1f62050200a07d0000000000000003e888877770a61d9679bbbbc4447acf1353ef0060005f9fffa39d50f6eec9643b44eeeeef1111eb3c4d4f60000000000000007dafffffd000000079ff22964e0a4b365f1ecc2e8f073b85c788fafffccffc3000403b917641da0268d3b799ffe5e8004be5daaaa08053e688d557e015f56e81aa080574000001a800000315109cabf00a28920803510000062511099daaf0b688a882d08887eaa9ac2e8889803111121063bbbb8887d02ba78821d8b1a9741b2eb18847548a7043b09caba21e851f970392bc0035d893c79bb3076d2dafb0e68f0fe20ee9e13130eef6ef0914479a63bfa1e883e2fd0f7c3b3f837000023627001c3b8015e6f04332c3344a229d969f8488e9a565d61f9060770206f5d48fe0eda003a4015f03f8803ba6516d83bd6be02b401423bd5ffa1ac08011c2efb1fb114527cef904722df28d711f77800a088a000035e1fa00982dff2fd88e04e906aca3 (by decide +kernel)
theorem h14_0 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_0 := growS level15 (certifyS [(0xd9c8b7a6324150,0x9876dcba012345)] 1 b14_0_0)
abbrev t14_1 : Nat := 0x2160145004f00c32029103a043c1c3003c021c10b8038802d001e10
abbrev c14_1 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_1 hosts15
def b14_1_0 := c14_1 45 0x1e9c522f5f8e27008e280e9022ba3d347001c84430b3e040eb202100bf0181013ff083128187077843f0231221e0a3124102c182612491b0c32976a804a12aa740585351411009245110db2977740881100550ab80090961315105610c610825492100aaa4 0x14a34d31e4e9599a9fdae59670d8b5332cfa0000000000000003f8000000000000001f7b71fec95b867402fa1118873330a7665778ccd0a76abfc144482b82bbb819cccbe673330ae0000001bfdfc000021d1087f0ccd6174444c018eeeeef33150ae2220199981452bbb5245e64ba00c0faeffef542199f46760f483e7bd0ef6f874c37e882f95b11e5ef5810ec5e4fe437df0282be2dd0543bb9bd05280184749ec05876c86a780e4f8ac6d8112d64004b85ce4435e53fbfa1e86decd80f40001f000009f311da8868f87a04985e4823a13d2c83905f9e801ed166bbc1dfee126f611427c8d2a0a4 (by decide +kernel)
theorem h14_1 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_1 := growS level15 (certifyS [(0xca8721,0xdabc9786543120)] 1 b14_1_0)
abbrev t14_2 : Nat := 0x2170345004f02c33428103a043c1c3003c121c00b8038802d003c20
abbrev c14_2 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_2 hosts15
def b14_2_0 := c14_2 19 0x91556291eebc01c988080ee4007f014102110b0ff08302a1b0a311811261095b0009781425016f0185001d50 0xc000000000000000ffb7200da740da732f75659999ce0a65dab5998c82b80000006e4cc399a000164a2215bd80016e2221fbaa6b0ba15f389b16925dffffeeda11d199e15a912c21d03334470e9f6da709235c84619e28741ffd4aa2f311480004b5c760560c853c6ea3 (by decide +kernel)
theorem h14_2 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_2 := growS level15 (certifyS [(0xca8721,0xdabc9786543120),(0xdb9643,0xbcda6879534210),(0xc9d8b7a6324150,0x8976cdba012345)] 1 b14_2_0)
abbrev t14_3 : Nat := 0x1211214c004f00c3202e1033043c1c3003c021c01a801a800f002d00
abbrev c14_3 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_3 hosts15
def b14_3_0 := c14_3 30 0xa60387036a033c032e030f03880112012101210ef224a98650d320090881201140111005153b01b7048110f30441107b04091101040580bb809f02110a49 0x62200000012e6f80000004f0ff0000000a22200000012422200000014c00000000002cf7778000000591110000000a2124367de000b66044078d2df2fa05b6b730258f116f86ffffc0835bd110ff0fe5bdecc1c8bc3c3c108f70ea4fa845101a10e1ec9057b9c382fc132c8339667b987234150134d3000350d809e0911cfa03d01ce01e1186386f8f88e08c52a6ea3 (by decide +kernel)
theorem h14_3 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_3 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_3_0)
abbrev t14_4 : Nat := 0x1213214c004f02c3242c1033043c1c3003c021c01a801a802d002d00
abbrev c14_4 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_4 hosts15
def b14_4_0 := c14_4 17 0xb4032e030f038801210170c3200590af1c511005044581b311010831024140cf009d24 0x22210000000a61110000000a60000000000164000000000016d66656777bc0bb17b84dacdba5db83da421e87a8178108e1e46bc6106e15b40408bfda5a1780183e1c0e0de6124f030fd0ee5b550acb5d485a08a59c72a3 (by decide +kernel)
theorem h14_4 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_4 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(0xcad987543120,0x9abcd786451032)] 1 b14_4_0)
abbrev t14_5 : Nat := 0x215014c004f00c3202a1033043c1c3003c021c01a8038800f002d00
abbrev c14_5 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_5 hosts15
def b14_5_0 := c14_5 14 0x78033c032e030f0388011201210102c150d32009088120150957061d 0x888800000051110000000921110000000a60000000000167bbbc0000002c888800000051724a717b2a797f02cfce6012c788b7c37fffe041a9ef086f008ffcbf9c40238115c6da88e046caf08a3 (by decide +kernel)
theorem h14_5 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_5 := growS level15 (certifyS [(0xd9543210,0x9cbad876452301),(0xca873120,0xdabc9786541032)] 1 b14_5_0)
abbrev t14_6 : Nat := 0x6440147004f2183203b1438043c383003c003c00b8038801e001e00
abbrev c14_6 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_6 hosts15
def b14_6_0 := c14_6 22 0xa60378032e030f03880121010241200530e32011c0e390014005401108610221007f05cf044102110421013f 0x1fbc00000013c88800000028844400000029deef0000000ae21110000000b6e474e6f420d2f87787f8821f7bf360d625802400b43787ba4047001043379ff83516dfae0721ce8eb4e238837742c849ffec1062f29c78661fa04178682eec3084e7ed006a046cb1c8a3 (by decide +kernel)
theorem h14_6 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_6 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201)] 1 b14_6_0)
abbrev t14_7 : Nat := 0x1291214c004f00c3202e1033242c1c3003c0214c1a901a900f002d00
abbrev c14_7 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_7 hosts15
def b14_7_0 := c14_7 61 0x5db0268e28566148ea91bd48614abe91f07a88c0608e57cc614ad08d8e9091f26088efd66137d401c88a40cf4a472005013f00bf8005018180bb040990b3853370c36a438851c04191ab85ab95a394ab952b211181518451200908091201028162c3088160c72c51a0514051100909510871100504052831110101b7048101710471035182510231 0x30000000000000003fc1599c7a8bab3de9f7d4cc70ae8a98433cc67aa619d85e8563dce61567989e85ea8ffa7f3fffffe413f0f7cd56953684b8669e639d2dcb1f4d6051efd8c0ca28423bc19ed84ec2559bc6923340fed88777ff0291b635a30971d1a0474fad9bd91914c2ee6a604490d9f78002ccc43fef340298400001998cce565300af800400002380000031c000001a88cddf7bbc29a7800031197f55ef7853000000f8005388800032f782e80000000700594acfe47bf432e9142af0c219cb64eb4411dff09c3803bdb4e0a7802bcb08f083dbb664433406f42bb078188222da717e86ffffc001be003d006eb2d3417800c02930e23243b0c305c1a092820d5ef1896965afc0e7a0f3a00ec61c01f3447802352307488451dff09e5db3181cdf25ee839d85d801ab9e8015967a6b0d681a1d01922a23afac1de1d84c0581008e0ea58c68a3 (by decide +kernel)
theorem h14_7 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_7 := growS level15 (certifyS [(196,0xd4ba98765c3210),(50,0xdcba9876542310)] 1 b14_7_0)
abbrev t14_8 : Nat := 0x294014c004f00c7202b103324281c3003c421481a903c200f000f00
abbrev c14_8 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_8 hosts15
def b14_8_0 := c14_8 58 0x206a00bdb36bfbc491f3a470c9f480fd6840ce6075261c4f65f001ca70025f01410f13812f013f801180af2c98a4c601a205200de301e083c08b402160c350c30281080d120108816405610551055015bcc3815d9c4a53444125fb480195240b5328058a0507330c05c905450504f1209510950495824101c14141418180614091 0xc0000000000000008142885e291dc184e1ffaef43adc47cf643cdcde83bd586c1bb6810000000000000003ee783075dbebb1207964c49456342d0d8703ffdd598001443bd10880014e668367800057c400001af12919755c154c5dfe1229057cc40016800000319978f46f8005b155480266702ea5767649d519759d2c930ef01f00afd1fd3f820c7acf3c87e582582d0af009c32ca3d07bffc0252cf2c16b8000000f7da75a837e0ff000df4c284d62096300ef0f4000002f000885296c7f80087c000001b8c18178ca25802804f2ec38565d89f89105a006f4d2b4783fe0655d83bb4b578d822f92a03687f4002fb877ff1002d99646a4822cc773b3041ffe2016c0075801849e8c3fda422cbd45de1de21f421987faf85fbe9b461bc7088786e05aac986a3 (by decide +kernel)
theorem h14_8 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_8 := growS level15 (certifyS [(16,0xdcba9876543201)] 1 b14_8_0)
abbrev t14_9 : Nat := 0x391014d004f00c3202e3022242c1c3003c1204e1a901a900f103c20
abbrev c14_9 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_9 hosts15
def b14_9_0 := c14_9 63 0x5b47dc5b9d4a8f23908f29408df4de81ad3e91e33a8a55605066da91e34a91f45491f44e91f46091f41e87f3fa8e26708df5148d5b4e8d5bf07f5232825cf65df2ac01ca780f070e470141053704090231813b80bb203101816a433c43088112016a5624ad01ab01229926910fb25c04f129112851283129094b1118555c435a4306d1120542cd4255a311cb0900838c070f1105048502d5 0x8b9f31d5d1efffc3db00ac37087f4c549f4000000000000000fab222969e70e43347d7e7ed3ffe7dc0d34d1e29f78f27dec7db772dece37d1d23abd5c56610e9280d9f47c01580dafffb4eabf00ff8644ef131e540000002bb077d1ed7ffffffa89f1063ca8000000575fffa3dc3aaccaee02ef261f44b9c1ebe3351493cee9776ac730dc9ceeff3cc0d2004ef207d14aeef6ec5f10da7b2e718e235dc4c367ba7390692f55c62fb021f97bb9dc1465bd0ca84414d1551aaaac02c8009a222000d4c6658099005788c4401a800000319989c4677785b00004235bde0c5521105b552fe999ad0b61fe00a4000600cc4438018c56c76162be977052fdf84471efffe0df702046420da834b06ffe3fbfc3deb4e0c9422c9d04dd71144707da07b83e8f81bb61d3a01d8fb700039728f6ec88351c3a21b8f7fff06e000c60c623f4edef1c419363459422f87b411041b6bbcd0622a319e6f0f53bd4dbc3f5e8212b781985f44929ff9903b1e3355eb11c0e6b082ca4 (by decide +kernel)
theorem h14_9 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_9 := growS level15 (certifyS [(50,0xdcba9876542310),(0xb9a8c7d650,0x6798bacd043215)] 1 b14_9_0)
abbrev t14_10 : Nat := 0x6140145004f20c3202b103a043c1c3003c021c10b8038800f001e10
abbrev c14_10 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_10 hosts15
def b14_10_0 := c14_10 27 0x3f571024d801c8441009013f87072289e0a318d38517006118400550b3c0cf029102c10261014181ab410102a140110465809f0409019f818f 0x1243323b2c4d110e283219a784fc320d421831115aeeeef0b3342efc44442beee65f155601753c9652d180cbb0e02284c4507110ee10921c386e59896e6aa1983d8acd237c2295eccca0f7b8475d83fb7bb2033089c053fc00000023be6b40b7e04c2700107d02d1ade8e1c8a947bd07fe8b7dc22238fb2096c870510ed7a804a0cba6fc4a3 (by decide +kernel)
theorem h14_10 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_10 := growS level15 (certifyS [(0xdc98b7a65140,0xcd7689ba103254)] 1 b14_10_0)
abbrev t14_11 : Nat := 0x7140145004f20c3202b302a043c1c3003c020c30b8038800f101e10
abbrev c14_11 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_11 hosts15
def b14_11_0 := c14_11 56 0x71824c91c2b040daac70dba891f1f06c0d7891f1ec91f00a71756e5110a861157e61488a01c84a02621202400a10f3013f00bf01810221830f70c308813c431d77c22bc20f5f86d4e0a329769c2a494401202108210481585320114011873790414005804540bb80111045304902c90429813b80490149056502d5809f019f001edc 0x14a05afea0066936f70823ba56c8a543dcc3fc887bc0d98b881a1ea2bbf218f6a43eaf0aea206f384ae1f5d59778818a8886fae1e68877d956387b800000000680001dd56c85a09984152640ef808ff07ff621b642b7aefad1907b3c8ea7ce217bcf8d1df4456bbbbbc289fed7778049100fdfffff0b2eef01088882b88680080000590000000dc4506373c002c881fd3da00154222200bbbc0ba11100067ffff7fff402ba55f9a2e969974530e10d047567f8a872f418143445fb3042c3a30a7dc7091c20e458df3d88e03fdc01be86a0e86fc004b00e592d5501cc0113c4eb0bc34a2bb9112e878961988a01fde01b80dd3080f544e4a037003ffff80037d0cd0280fc40fd80cfac80730047655741c1ebfdb04fdfc818077c480f7c3dfe3cdfe022fa0d811c116c900030ed048585a0ca7bc4ea3 (by decide +kernel)
theorem h14_11 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_11 := growS level15 (certifyS [(164,0xdcb498765a3210)] 1 b14_11_0)
abbrev t14_12 : Nat := 0x2160111004f00c32029102e043c0c3003c030c00b8029802d001e00
abbrev c14_12 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_12 hosts15
def b14_12_0 := c14_12 17 0x6c0c3487034b030f038801440112015833031f20110821110181a74005088110090805 0x5fb71fcda740da7330bc0000000027c40000000029800000000005900000000000b3bbbc0000002bba3758b3f5bcbf089090c0897b6bc4ebc45018e77f089302710b70a43f00107f8e689eb08a1fd060668d31f40e4218728aca4 (by decide +kernel)
theorem h14_12 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_12 := growS level15 (certifyS [(0xd9b7a6325140,0x9c76d8ba102354)] 1 b14_12_0)
abbrev t14_13 : Nat := 0x20e010d004700c320311032043c0c3803c003c030c038802d001e00
abbrev c14_13 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_13 hosts15
def b14_13_0 := c14_13 11 0xc3034b033c032e030f0312012101107390c704410409 0x980000000051dbc00000013c4400000024844400000029bbbbc0000002d888800000051726b9f3c5c997cf211bd1b12c2c88c04c4713dc20d211e434920b0a4 (by decide +kernel)
theorem h14_13 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_13 := growS level15 (certifyS [(84,0xdcba9876453210),(0xdc9810,0xcdba8976543201),(0x76a3b2c1d0,0x123986754abcd)] 1 b14_13_0)
abbrev t14_14 : Nat := 0x24d0115004f00c32032102a043c2c3003c112c0298038800f003c20
abbrev c14_14 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_14 hosts15
def b14_14_0 := c14_14 102 0x8c87508c7b5a8c8d7e8be2368b8e0c8bf34c8c271e611abc8c8d788dc1545f15b08d5b3c7cf0606c17686e80308dc0106147943f0c4c8e89b86187e01006880c8e1001c98811fbcc007f01410d17013f0211042108092185a0112031b443b0c304810f07f0837d337f1359bbe6c32249240988218811803120392891888113d81450e310092861884114d3312131114f33130128512a45084924210b0f400500835c031f90cb40410489208da085a02128a521998015201d8419197b08c1118109810c6151114891152141ef81a121a903a11048e422658265062102a5016768047710050485864d 0x25255e844579c38e3ff678b5bb95e7843cfeb4dc7386ada9d2cf7d3010bb549babd47dfd0e02fe11bb3f8f2e6f590cf6b651883fd6e7e1ab5c92b9da81f45b795285b518a1fc78a9835b780548cfb3cc58b6873330875e433cc1dc26edec3ec91bdc0d702ed249f436294671d823128fbc40059fbf6a000755dea275b0775b813e80fff07f80007f81f60eebfbf43f19d4ea8126019ebaa0538f66425c460fd27db37daa94431100a22200000012422200000014d8ddeef07b332b8884442b80000006e2a0f557e0146a8200acdbbf006a60008462200ac43bc84000016c222af1199c16c2a2200ceaa9f99335c16e004c8480018eeeef220f40ae2221f777761642ac3b966144bb4431521bcc0a184221e831be28219e11f300f63dc1a01cce7fdd81df2c110b5663ea0e10c44001bc224d78cd730117c3c3f8371fff8003b6800e802c0293386a061ee9627e86fd004500e52e9bd287bfc40fc03d7a62185e2280000001d839e410e218f34c0784172641e0732106f470451816e6f98920000869a89a60eeaaa90adc2a2c0308a00201380000158756b970f7fff8006af8479843d07c06443b56de4230ff702128888a0000000e4c66bde87bce7cd908453c0bf183b69e09d872781dfe1ba3050e0d579a9641c9fdf885fb0cb7c353f92a3073f01fb80760044fb80f837107019072f0344a83d7ee805258046f076407fee845f5114bc7b0ac004d004ff8ea9ea08a08ce7b04a3 (by decide +kernel)
theorem h14_14 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_14 := grow level15 b14_14_0
abbrev t14_15 : Nat := 0x213010d004702c3242c1032043c0c3803c121c012c21a802d083c20
abbrev c14_15 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_15 hosts15
def b14_15_0 := c14_15 42 0x644ee425c4868f23908f29428448528459688713308fefe401c9c40b0f21d2d4eacb49dfe6a321a1121131015501f043201156011c410aa1b083909304811881122130a318211433107310056e0f0271056108a922a928a522a584f701e1 0x20000000000000007d401ef02efe00f000428000000000000000818806fb4aa3b21973ee88fe0d13f37aaf0fe4692ed29b48bb2e7d15f0894ee909629dfb8afa2b982fd1dbc88886d578001751111fcdeaf0ba9dddb0e45f25d6d65b07c22ab73fba82180000000f5c19d7f07a03b4b17ec39fb0edddf11c809c270a70610df5f8e9f0eef4ef4bb10ec1f4adc08a1c21c2d0ef90187324d13b077365c3dc1f9e6302904f009c363d4207b807c0a70003ad130155c453dea23f5893ea07bf3c4588a1c15a2289fdb500f7f0004a0006418f80de42480000000f64d49a0b0a4 (by decide +kernel)
theorem h14_15 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_15 := growS level15 (certifyS [(0xdbc896534210,0xb8da6c79325401)] 1 b14_15_0)
abbrev t14_16 : Nat := 0x215010d004700c3202a1032043c0c3803c121c012c038800f003c20
abbrev c14_16 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_16 hosts15
def b14_16_0 := c14_16 63 0x9021e28c7bfc8c7d0a8feea08c8d426e7ffa7ebcea7cef8887bf01c988009c4c007f016105717201d6ce0048220d1702110c092185c30bc005201130e30f07f08321a1eac32249d1114401f023122106a1218920192015519116811ea6bc0c81100904411ea43434333121300514b3108541d140854891048980eb402102e1048522a50904764015515111a11145 0x990f0f55f66afa39daaed547de005b13dabe35321629b9669f464ba41bff7402f7d0ba8accbaa344e8507dffad6896a87ad333e8ec336bd4ed7ac63de51aa190909c1ea79498439f896cfd5fbecccb11117815666ae777440aa0000001bfe00000021800000000491f00000000a21331faabf00b68880003541004333510c00027a221b335578591515106333488887782b9fe7577784910bfc08778c2e88887ddddd8590ad6d8f9de92eac69f112114e9171807a2b0b3efc45f77ffff8430cf00e81ec0020159fff60002186b4a4439edb31eb0ff9e7fa807b1d873af4457c471033010eb6a1eca46b831e4ead80de8e36140ef377c27ffbc2221ec00411c05b4570aa1d80300293a53c78044b0e208201e86783886e9c811fc3db805200720045004d101500cd9fbdc61cfef6b3f711689753b0ed46745f87bed8c61044521bd166f11c0907234ca4 (by decide +kernel)
theorem h14_16 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_16 := growS level15 (certifyS [(0xdc9843,0xcdba8976534210)] 1 b14_16_0)
abbrev t14_17 : Nat := 0x213014d004f02c3242c1032043c1c3003c121c01a801a802d003c20
abbrev c14_17 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_17 hosts15
def b14_17_0 := c14_17 16 0x1c9880362600307e408075c007f6e4f083109910391030f011f01850141164502950449 0x8a55f778049a866de7704b03bc7fb7c82a877bd666300af711690f380d2fb2b7ca7ca25b77b39c984925a7d8621e99983104a05b0ac8003a000bfcb7fd0008e04a115e1127e94a66208a0c906f24a3 (by decide +kernel)
theorem h14_17 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_17 := growS level15 (certifyS [(50,0xdcba9876542310),(0xc9d8b7a64150,0x8976cdba013245),(0xcb97a5d48160,0x4bc57190ad3286)] 1 b14_17_0)
abbrev t14_18 : Nat := 0x216010d004700c320291032043c0c3803c021c112c238802d081e10
abbrev c14_18 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_18 hosts15
def b14_18_0 := c14_18 77 0x3898c0e62f67eb86c8e89b8e3ef83ae8c0554f887151690169091e5008e7e6608fce68921e60e53c68713300f7f4d78e68c88709021e20e64dc91ee5c6918a6c3ff8c8b269022f00ac8526e7ffa10058001c88006b86401ebe601c540212011032104818707903354903e949d3785bf2185600521a1eac38fa60030217e228923814151d1114291521140554401f023122131811311138151911ea6bc50e30c811fd75404413433312114b311a11005058106913301a0f7202d2165 0x184effcef80f0f003eb119688f1109ee79f46374c7c973eccc4fa0000000000000007d6729746ac8023593e9dd2b5659e018cc7927b4c389a3f4104f37fffffc80000001e65372d9c969a89307f92cda152648419c2837affb9d66165001dd002f7fd003001afd87683c57fe000ea78a3048f4e000d6c198e7f9859a927527d46314cf49edcf355fd6c06672078e7dfffffffe00000073274e95579bdaf81dd805651f3bc88524fbfffffffc0000003bd4e7c665acb63931f400979b58c85fde77f13fe109d003003a9fffffff60000003db839c7c94baf33f0fe47a43ed4cb502857d1110000000532a3c557004ba087f665d8534f1aeef0ca15e64533399a14c5444418cd0be1de020ae2f2fccddd0a6432eee20f30b7e223ff777616404400000002ceb59f04ee4897400093e688a6a76a998866ef2670762d19d7f086b16ed3c845e000000737fc80066711898877fe8025b113dd2843f3c18e40fe1fb6906bd527f0076229c29c1fc8bb37dc2186780740f600100af295067820f3c402fc11669a814d4163be87e19e1de43d9ef9c2b60ae38621bd79843de145853ffebbc03d80082368ae16c3b000ac009ec2fb43588e6c246543dd54a52c4228a8ab817849c1119b87234cdd4c91260ca5b096a4 (by decide +kernel)
theorem h14_18 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_18 := growS level15 (certifyS [(0xdc984310,0xcdba8976534201)] 1 b14_18_0)
abbrev t14_19 : Nat := 0x2160115004f00c32029102a043c0c3003c030c00b8038802d001e00
abbrev c14_19 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_19 hosts15
def b14_19_0 := c14_19 20 0x8c7b5ab403a60387033c032e030f030721340573c410f34401120102312101001dbc8ad7a206c1201504090557 0x6ae70b1a922fdec3b0a100000008711000000097bbc00000014444000000248444000000299ce6f00041b28ed4cde853b55fe4cc4215f7754b1111057ddde00000015dbc00000ec43888000028b70000039231fc33de8536dfdc48e40097c24eeff4f12c1886384024ffeb0000f408c3ca70a4 (by decide +kernel)
theorem h14_19 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_19 := growS level15 (certifyS [(0xdc9810,0xcdba8976543201),(0xc9d85432,0x89bacd76452310)] 1 b14_19_0)
abbrev t14_20 : Nat := 0x2190115004f00c32026102a043c0c3003c130c229801a800f103c20
abbrev c14_20 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_20 hosts15
def b14_20_0 := c14_20 32 0x2e6df8a7df808a7291e3508fbd42807fb08ebce89018808e89dc91ee268e89da91e340306ca6673cf414718801ca30013f023101855977069144111311110d042911450589048d05c11d31142502d5 0x2a81e4bf38936dc43fa60c654e61fad0ecfecc3bc43c612656c7de7abc3e88d28ca7a836ad813869821f69dcc86ec07c2d47043cb4ee41a61e818fa1f7fff800000000007798065a91e2cc0993efa6de525295ce08ef70a840e29f2ad487d83bb7b30782c43e7b02f50c1fff8f903b0331fedf1000a7331d4c40027bbbc5b800002de000000d44000018ba267d1dc0ecbf860fa9e4452a6c197611ed9f755e447d095455843d002dfe211c5ffa003824da61f3e4116004e376ef03702fe9fe2093c1fe0001ffb6239331140e68d0a2a4 (by decide +kernel)
theorem h14_20 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_20 := growS level15 (certifyS [(0xdc9832,0xcdba8976542310),(0xb5938271,0xdc5a3216b49870),(0xc9d85410,0x89bacd76453201),(0xb7a65140,0xdc7698ba103254)] 2 b14_20_0)
abbrev t14_21 : Nat := 0x12222111004f00c3201d102e043c0c3021c112c20b800b802d101e20
abbrev c14_21 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_21 hosts15
def b14_21_0 := c14_21 21 0x8f56d26fb3982ea14c4f3eb401ca3081370141807761e40c61d2f01105d301061155111311830f0c0d01c11531065106cd 0x4de587965d01e5ccfa3c2c7a19b86bf9d885418c854af55738b183088c43a11053dde066cef00b2e40000c4667d2000014f543fffbbc00ba9e4f64b413e5db401b386b34d622c85c3a8cc25ec01bdc39fe98016b2cca1c07ecfffd803d6d993c56892fef7a887634c69f5a2380f07e5008e08c50a6ea3 (by decide +kernel)
theorem h14_21 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_21 := growS level15 (certifyS [(50,0xdcba9876542310),(0xdc985410,0xcdba8976453201),(0xb7a65140,0xdc7698ba103254),(0xcab987d641,0x6a9cb78d513240)] 1 b14_21_0)
abbrev t14_22 : Nat := 0x18a22111204d00c3003f102e241c0c30234012c00b800b8027001e00
abbrev c14_22 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_22 hosts15
def b14_22_0 := c14_22 22 0x915c704b030f030839088960cb2005018141b3014110f39037110140bb8009021108550411805f081d038f4005 0x5f7b1fdca740da7330b1000000000a7a49a6ab5bd52ffadea9439c02916d5c4b000b0103b000423eb61901a11cfa1db86b859a5867ac0bbd0e401c1f0d53eb0a11cb0a060cc84cfe01cc619f1d0f40746f7ea07280f047f1c2c43c450000420ac5886ea3 (by decide +kernel)
theorem h14_22 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_22 := growS level15 (certifyS [(50,0xdcba9876542310),(0xb7a65140,0xdc7698ba103254)] 1 b14_22_0)
abbrev t14_23 : Nat := 0x454010d00c32083003f10320c3c282803c0238012c032800f001e00
abbrev c14_23 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_23 hosts15
def b14_23_0 := c14_23 10 0x1d030f0344010a251201080d309f040900770231 0x444000000028800000000002df3337aaae00ae19990aaa4016489966777782c9737ec9fa25cbffebffe0023bfdc003120ef38d311c06c30a8ea4 (by decide +kernel)
theorem h14_23 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_23 := growS level15 (certifyS [(0xbad65432,0x6cab987d452310),(0xc8534210,0xd8ba9c76325401),(0xdc978643b1a0,0xcd1076985342ba)] 1 b14_23_0)
abbrev t14_24 : Nat := 0x18b0210b204701c3003f1434240c0c382340234012c00b801e001e00
abbrev c14_24 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_24 hosts15
def b14_24_0 := c14_24 17 0x915c748d030f0300c15a21011201903b08351005062f014181cf08cd081d02110411803f 0x79c4e67019da7f16b0a088000000055de86d9bc0015c217926440016dcaea8de841e5f1065f15e892001e081b8f7bbd9288ff8e1cf704520d100bfe01f20cd000000cc4fa002f000043bc6002db9639062047aadc8a3 (by decide +kernel)
theorem h14_24 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_24 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcb8632,0xdbca9678542310),(0xdab8c65140,0xa68d9b7c103254)] 1 b14_24_0)
abbrev t14_25 : Nat := 0x293010d004702c3242c1032242c0c3803c1214412c21a902d083c20
abbrev c14_25 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_25 hosts15
def b14_25_0 := c14_25 60 0x9017d490285290173c90174256078e84e218566c2c87128e64d7946fa77a63cbd601ca7805da0c079c660283c601ebe61056ac0b0f040901415278940394fc0a11239e4070c394332011048121d388b41381a52c87882d121860cb40295251f0432051f023122182618a210aa16fbe5cd0c3105910290ed23414b3108510550a5104414a4720054b07128902a902d1812d 0x80407086df9e493d41bbd2a6849f738ad241876f81fe5f88ffa3ddf964c6d1b2f110cffffcfc4403003b81e596f5764e0f434687f66881000c7f07fd1fe3be0129dce12c53ce32946b6e767a24ef81529d81702096de5e3bbbb2053255889acf0a2fffff20009610ffffbcd0a620037211046f37787fccc2ba200000d44800148846ab32bc29dddf0310010affff94895402b91115565578590d0fffdd0d0b3fffe244412480c001890000290c3bfb7b7442ea7896b3428b9775a5360e10f53565d888a5e9047c0064012014f0784b439341ba19c22901384e5d5bd443d6027c2b5e40b9c043de002801ef7fa7f61dd83c95d81175c060ac3890c087a21dde01bc4cb9bb87ece3d01076c429c2d6601e9872f922952045b007853a1e2ed0e600010de66118bc32a07049781b02b6a87da808225c04fa423c03053a6ea5 (by decide +kernel)
theorem h14_25 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_25 := growS level15 (certifyS [(151,0xdcba7896543210),(0xc4d360,0x34ba98705cd216)] 1 b14_25_0)
abbrev t14_26 : Nat := 0x991014d204e00c3003f3022242c1c3003c022401a801a800f003600
abbrev c14_26 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_26 hosts15
def b14_26_0 := c14_26 23 0x915c70915b306a030f0334c3083508454005201120090141018105730871048180b78401812f045f081d0211034f0409 0x11656556999ea1a9de9452053b4d2877930b3210000000a7a4d4e3a4e7f2f8f1221aac4936dea943b61e23d2b8923ffe1fc623f907e1087e0008477473ac9845293e02b4000236d93ec072ce236c35803c23ffd40001e87a77f7908e80f046000087e90480788b00004608c50a6ea3 (by decide +kernel)
theorem h14_26 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_26 := growS level15 (certifyS [(50,0xdcba9876542310),(0xa8c7d650,0x67b89acd043215)] 1 b14_26_0)
abbrev t14_27 : Nat := 0xb11014d204e00c3202e3022043c1c3003c120c21a801a800f103420
abbrev c14_27 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_27 hosts15
def b14_27_0 := c14_27 28 0x90f54cfb8b8d5aac83903c1005013f040980bb01c84c6e030de32808811911083108590481045712050231024122110a11012de4070f20cd281120590449 0x40867b8af7c7f8dfa0f685f16eb78b21b0fbab33d7be8ac4ecd307125fdb55c0164c666a33180578000001a9109cc6f778599547c0f2f042ea7aab0e2e1a97454121d0ed3b9e47604789c50b1c22da6dea884107db0570437c238bda2295ff7000f6c80540420c7f77f8396dbd53873a58fb81bedb1cd1a88fe3335de1f9600dc67479a71145e7c2ac84794c35d03b020bd79011e4349a10aa4 (by decide +kernel)
theorem h14_27 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_27 := growS level15 (certifyS [(50,0xdcba9876542310),(0xb9c76584d1a0,0x1790b4c56832da)] 1 b14_27_0)
abbrev t14_28 : Nat := 0x216010e0085004320291031083a043c03c021c012c0384034800f00
abbrev c14_28 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_28 hosts15
def b14_28_0 := c14_28 13 0x4b033c031e030f0311014401d0a3400980e704810441243b2405 0x1dbc00000013c44400000028888800000051000000000002ea92a039c564cbeb0dfed3623a2444450425cd20e510f65c03441c8f778ff808ffffac0004503c645120921650ac68a3 (by decide +kernel)
theorem h14_28 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_28 := growS level15 (certifyS [(0xdc9843,0xcdba8976534210),(0xba7621,0xdcab9867543120)] 1 b14_28_0)
abbrev t14_29 : Nat := 0x8860115204900c3003f102a24380c3403c012c00b80324027001e00
abbrev c14_29 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_29 hosts15
def b14_29_0 := c14_29 25 0x915c4c8dc23e3c032e030f0311011301096170a394c308c10851a001048140eb018120bb202108650421107b20051005221f0409 0x5debf429a6a9c440faf8dae73eabc2781b85110000000921110000000a7bbc00000002bc44400000002da91dbf169bdcbee110a37a1271904b787a0080fab4e2043940013a7f84b16f001072f8401383d78875207387c85883ddd21c794228fbd7821dcf131010f41bdee61cffff8d0d774040003ff21ebe0111e00008c216906aea4 (by decide +kernel)
theorem h14_29 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_29 := growS level15 (certifyS [(0xdbc876543210,0xb8da9c67452301)] 1 b14_29_0)
abbrev t14_30 : Nat := 0x8930115204c00c3003f102a242c0c3003c032400b801a8027003600
abbrev c14_30 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_30 hosts15
def b14_30_0 := c14_30 28 0x8dc19c915c4c616e3c2e030f032647084582014401120100a8520a2930cb08c9909f100908791005042101410481110141ab0211223f229f083d20cf 0x1039ec27e6dd46819035b795e7f38e9e59985cab6322000a21110000000a7cd0da2ab402bc8000019cbc65553009e0000000000167777800000057937000004374b961b9dd897f4837983847801043b83b83e1f899ace6408f1043617ee77de50f51043618e802e007dc21df3d117fff7f707a21febdea23ff7ed00011780173ff88033bbeaa86208b66fc4a3 (by decide +kernel)
theorem h14_30 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_30 := growS level15 (certifyS [(0xbac8d7542130,0x78ab9cd6450123)] 1 b14_30_0)
abbrev t14_31 : Nat := 0xa920115204d00c3202d102a242c0c3003c030480b901a8225041e00
abbrev c14_31 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_31 hosts15
def b14_31_0 := c14_31 26 0x8c7d9c8f89de915178915c3a91e4f20f1ab2d0a380b7042164f4a062efdd01883194170e59802f03080519290a310351096150bf0581036102990271 0x2bd43f83a8b659c47d29924df5b3a4889902a1e02f7cb454b823faa600003ca5bdfd0214852ffb91ccf15517f91896dd5ef05bdccc12a78000310ccc3aaf7b82eeba0c6a871a97569b4cc588a25cc22b886dcbf110e623ec605c470e2374bc89276ca3103d5c40210043b175279211c1e1b3922083be982908e038581da23f169d2b07e1a51af9212403c00b3c47dcfefd0dc0709aaeca4 (by decide +kernel)
theorem h14_31 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_31 := growS level15 (certifyS [(0xc8b7a6324150,0xd8769cba012345),(0xa8d98632c640b3725010,0x9a28d63c40b751)] 1 b14_31_0)
abbrev t14_32 : Nat := 0x215010b00c700c7202a10340c380c3803c121c212c42d081e103c20
abbrev c14_32 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_32 hosts15
def b14_32_0 := c14_32 36 0x8e8f8c8e78c68927966e809c9023a48921e69022042e5d0691ee809023d28e89da8e89dc9023d42e6e168fbd606337ac01ca780308380321031f0411239e5ef083048101c8946b57138104411125330144010f130b1b130901a50169 0x100171dbfe7fe240f28a547bb286ed0f67d200293b1bbd76681fd5dd6a21e5751129edcc71091c11c4d247f18d77a81f70ea7c3ef6e08b4975a2af14feb88783761649af3bbb914cab1480597e41e0ebff1ff14061ffe1e2879c01d80f383affc7fc50184f23252cd550bf71a0d4afb4ad2fd31e03c91b4504900365371e5daaaaa8053155e6af7c26ece62991908591510a001000b30000003522329acaae0b320fffecbbd0b6446a40c43ddde441e616d3bd3e749cdcbbecdb7b6423805efa1f88f44012022127c06ec3408aa00e8835662c0a43be05fbc1abf62095430aada447e81fe201ec0329064ea5 (by decide +kernel)
theorem h14_32 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_32 := growS level15 (certifyS [(186,0xdcab9876543210),(118,0xdcba9867543210),(0xdc984321,0xcdba8976534120),(0xc9d8b7a6423150,0x8976cdba021435)] 1 b14_32_0)
abbrev t14_33 : Nat := 0x299010d004700c32026103224240c3803c1214430421a900f083c20
abbrev c14_33 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_33 hosts15
def b14_33_0 := c14_33 19 0xd1dfc3df888d548ef460f083c71f04812e0362433623210144011201014104411809081108810867 0x988127c905e321b741a6828817e176813b41a6c2b93312fcc619f5340dac4b763cd3660cb68014eed265f5df787670937bffc003d2dc47e7c431c2c8fd0fefdc165884761e2fd873b6898b0e7015a14b38bede04107e4053d83f9243ddb1e650726dcd82d269017cf4a6 (by decide +kernel)
theorem h14_33 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_33 := growS level15 (certifyS [(0xb9c8a7d6432150,0x6897bcad034125)] 1 b14_33_0)
abbrev t14_34 : Nat := 0x34c0191004f00c320333022142c2c3003c0124c289028900f001e00
abbrev c14_34 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_34 hosts15
def b14_34_0 := c14_34 40 0xbf4740db9c01c88a3145d808091c33824f80cffe437f23a2c37883404151ab81118811211120194d2b492f4d270d1f02111009c08f200d18bb40054401203104091533018111010881048140b7803110050805 0x13f0b3f9010e894c7ba31405dc972c06a7839998de000015c5546f3bbc28cc87bd95de15576efe92110578f8000100005b2fdab60cb9d97c3664a9420a9a5ce2d08e7f7f73f8452e1c084043396c95e883c4000003d40af02bc14b30bfd69a14be1a02b2225c8af0969006f7f92c087b8000006612dd7fa823935a7520f4002014f1f4c73c88f08278067d8ba98673ed97c0e510310ac31bf001ccc084295322b833cf5ab41aa17e11943c3d81d80003f000084f8408e418cb122a4 (by decide +kernel)
theorem h14_34 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_34 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_34_0)
abbrev t14_35 : Nat := 0x64c014b00c72183203314340c38383003c003c0308029001e001e00
abbrev c14_35 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_35 hosts15
def b14_35_0 := c14_35 10 0xf03660180cf08051005842f022180110441043f 0xef7780000005911aa336f0005b529453616cb97c7bf8e88847fba2e9b822c00211a856f806ef9084700260506e9cca3 (by decide +kernel)
theorem h14_35 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_35 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcb8732,0xdbca9786542310),(0xb8c7a65140,0xd7869bca103254)] 1 b14_35_0)
abbrev t14_36 : Nat := 0x651010b00c72086202e10340c38282803c1218212c00f001e103820
abbrev c14_36 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_36 hosts15
def b14_36_0 := c14_36 56 0x90220091ef9c8e21728defdc8e26b64034088fb7ac7fb3108feebe8e551c91ee8c60b4e05f15bc3f0c8261ed74224838194712010441031f0809041180bb784394812ee54cc3db157f810554897ca32ab1503c430821153a9c9111b0052085ee015b031e2f055cd88901c5011241aa05824503c19189101901690321113101858049148d 0x2776a204e98643a0a06625084d16970d68faf9a61cde0d9e587204ff807b52817fe9ce41f5a3195661bc240c4d7eb2750192a14ff13f1290cb6369ccf7185920e85af38e47dbb76450ec16f70e1fcf0371982df7ee11eda612e1dfbfe20207fb011fdc3ff01023a83fb808f003fbf8eeb315758b8b7e3ff7dfdfe0260013dc882f733402c821dc00d4800cd6eee112180593bb0001a88a000310f029a0eef0b3343000988d0b6224820c4bfffbbb7fc2cc55f5c3ffd3975167996420f0de331e117d2efd1808b4f0d93e8862f0e7432238d688d439804042f6cc0577d6870a88792045401ff00200039f3609fd843d3a89340fd703d044c47e0000003b33be0ec2229c385f81debc6fa61da6b4eb7021d2744e01dbf33c68c11553c3a3a2094808b007ef878ef877b47e4835110e060ddc2fd4cd88b308c960761dcf9bc20961046f4aca3 (by decide +kernel)
theorem h14_36 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_36 := growS level15 (certifyS [(0xc8b7a6325140,0xd8769cba102354)] 1 b14_36_0)
abbrev t14_37 : Nat := 0x930345004f00c3103a103a242c1c3003c123440b8018902f003c20
abbrev c14_37 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_37 hosts15
def b14_37_0 := c14_37 69 0x8ff5822069a490287c5111442b3816309f7c91c19e2cd7b42cd96491c19c51006a7fbe7800d0ae013f0c210c098d130f070d1711018005021140eb80411009bc0370c37155d44c0120214421b09340112581804964f2189133848921915445e0c3828129769c726b6149c329e10912816fbe5c90e304c12491105930e320151205300504a104718189058930b3a4001ce4031f2074bc40bb418110bb1085 0xfb7d112d8e564e73d9887f2443599be3481df0b40004976b54f22dd9045ea169ec83ff44966e89b658538fee10fbf7c6de758fa05ba3694fb38f40347f0a7d6f0fbf7f104f3811566f9ce98e94f6ac910f62a04dcec7d72f31ffeda4ed0a7b24ffaa651eb22cc7031177e8cc84164dcef006aa22000220145111aac9ae0aa088102d40033bb6f81789210290440001ab3842b087bc2dfaeee05e4a2240c6a81fb9333216c011014fffffeffbc0ae959d6d767e65d01fee00dda1a63a1cb3a6aa61d801121475e80434607aea0839f93fe0761c01d167669873221bba1b81d1eae0114fffcead10e008108cb16b06eb44bcb877200fd50e6f8007807a20ccf1f10735f428e10d2a29581847def5c2b02307c21d3e81ccc00f321d8a6f3b86f216d9fd045f53f9c1a99123d80f574f1456847322cc16fb479f9908e685e11877ae9d7e877cc3ffc01fa50076327dacf08a5801d000a83c1a1839c00aa74259a08a5 (by decide +kernel)
theorem h14_37 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_37 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_37_0)
abbrev t14_38 : Nat := 0x9b0345004f00cb103a103a24241c3003c123442f0018902f003c20
abbrev c14_38 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_38 hosts15
def b14_38_0 := c14_38 33 0x9028e88f5bf28c592e91bbec8c38e890278c8ff5b88ff5a600d50211426b40eb8d13201111010c8170c37122b462c314c51205300504292c45030f0141011f105d10ad1c55244d144d048d 0x145ffa000bebfff47bd74fb62d7250d6d28355f8b84534447439fe98ccb372d186c68fb0ba319a6fc878503feb56fb6147d3f8d4811c004b3fdee00027b5272c06f45b38037020087bc00001666867137bbe16c00008c861ffd779e16c7bb80188890029002221ffdbbbfc1662b3b59c4104bacb55635023dff5335b08feca3e4a44532247b01e8f2ebd1488ebc2202e023fd469d591150003a57fb00077dda1ae2623824fcc7b4497e56a9c3bf8679e3e22f88704e56831f076070ae84ca3 (by decide +kernel)
theorem h14_38 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_38 := growS level15 (certifyS [(152,0xdcba8976543210),(49,0xdcba9876541230),(0xcab5d493728160,0x4a5c3120bd9786)] 1 b14_38_0)
abbrev t14_39 : Nat := 0x1150345004f00c3103a302a043c1c3003c122c00b8038800f003c20
abbrev c14_39 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_39 hosts15
def b14_39_0 := c14_39 50 0x8e25bc915b1a7ff00a1e9c5210b6d00141082902110f07bf133e57c36ff22be083c08b028150c340cb401188912891b0c308c1848110095921015064001ce4031f10db0489249190a310b308a1202100bb01810085426548614421804104a1c0055225010c78055711051825 0x19a9ff1b26384e249fcd0b507fb4ff4aeb4085913411b02e232481d61c76e05c373e3beb87b7844210ae22a19c0000166622fdbbf00ab8887d7776005d4ef55f8b88f2ef95fb500f75cfe2be10c51f1d3210dc419e26447300ce16e000d86778890f4403b85b0001df78ee8ff11c1fdfde1ccbded021dc0082101fc2342706efba0bc4bb4ccdc5883d0248569401d70a9516c228401e15e9d24e41d8ace9ef0f5383b05a80036a093410772ed47e0e40003b00037d608a4dc452be0d781e80e3d9ff81b84c7330608ef8328081feb010050f7dad43db08a580360026c3a7fb0e40709234ca4 (by decide +kernel)
theorem h14_39 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_39 := grow level15 b14_39_0
abbrev t14_40 : Nat := 0x29a010d004700c32025103224240c3803c0214530401a902d001e10
abbrev c14_40 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_40 hosts15
def b14_40_0 := c14_40 22 0xd1df00bf85172e036243306322631209210112010121040928054a43014104411e23180508eb402108510845 0xded011d4a97ab29df68a85ef57e016cb7330c8f8365f2dc47e7c430da207c1ebbf082930021c4e11cc58e50088ba4bfca877909d0a41be3c01c800000b4af2103420c0f4015869fe600f6116b3107a181a0567f277ccd0960045002a002013872a16e34a5 (by decide +kernel)
theorem h14_40 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_40 := growS level15 (certifyS [(0xb9a7d65120,0x6c97b8ad143052)] 1 b14_40_0)
abbrev t14_41 : Nat := 0x1920345004f01c3103a3428242c1c3003c122450b8018902e001c30
abbrev c14_41 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_41 hosts15
def b14_41_0 := c14_41 67 0x8f5a8c91c19891c1081ea2028c59ba30a52c2ed9c0206f5491f3ee91f46c81bdf22069a22247e60b617a070f01450421080902110f078401210500524240eb2029100980412021f08370c358052891983320312095e0c3726bb0c308c130e309082830150d3b8d1b0821852f510502218201031f0b0f800924d1240f542074bc40bb408510bb108580bb40111055843f0485088500d501c5 0x3a43ef8847ec5548f729b2eecd960214d90685000507ffbf001e500e82b756a18458fb88d873bc740108f3ff297cf6254848a69f511e2a82e208c4ee7f7ec60ff89eb2a849ff3aeacd0fc6dc538fb1454cbc0e48eb23bdfffffffd8000049f5e285537b2fd8751c0ccd75311009e2682f978001661120006bab7804c8002ba8876e80005110000062888ceed5805500140063ffd800c666e69aaa80570099fceeef85b080000330000052481fdb5ddc16440000188bfff7766782d88a88298aceb67b2f32e82f02f901159b05c00ee008bdabd5c39979fa95c22d0454e21df886ea3788f002084c2e80287a410082d485253eb11dd4fddb7e24e4c784ef9e8ca41fc5368481d9c03643138ec8833c98f09ff4210deb0610d5fb008df6865ce88b4bb4b48761c21c2d2c00ee00541e0c4c1c8030029067db122092004661ca3b07a32d1fa6e239000000d700da0ac07bd4c0847e16da062084caf06a3 (by decide +kernel)
theorem h14_41 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_41 := growS level15 (certifyS [(96,0xdcba9870543216)] 1 b14_41_0)
abbrev t14_42 : Nat := 0x1d0311004f00c3102e102e043c0c3003c130c22b802b800f103c20
abbrev c14_42 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_42 hosts15
def b14_42_0 := c14_42 28 0x1e697c0e64dc7fb8b68ff0626c0e0e8ff098013f0231424540bb404124207c120113015531c411120981dd7cc18b228922195d014611430f440911051d310259 0xae782f0651494153da630fa1f35f6f5f681e84907636a1a839dfe25e6a28b3b3813cb66e4f46850c8f372149ce8eff2fdf97cec0e000000d443ec00000288444f677bbc2d87fbbc19feed780041aa98087dd585b8ad55f582cf2e8754dbb888fadc3222104b4f4b783f0165b143ba401bebf8201aa47207039460ed1760921ea6f79e12530266d2847801378fb3c8e8925a8cb843d0d31cc7e11c26e98a0ca4 (by decide +kernel)
theorem h14_42 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_42 := growS level15 (certifyS [(50,0xdcba9876542310),(152,0xdcba8976543210),(0xb7a65140,0xdc7698ba103254),(0xdcb5938271,0xcd5a3216b49870)] 1 b14_42_0)
abbrev t14_43 : Nat := 0x1f0311004f00c3102e102e043c0c3003c130c02b802b802f003c20
abbrev c14_43 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_43 hosts15
def b14_43_0 := c14_43 60 0x6c0c346c0e088c7b568e25ce8e277e8c5a608c588830d58e00370c0085018100412c2976bc10f34041100924207c3c43804182410f0780058f0312012101903c9cf203c4112181a289b0c32c112977ec70c3448126498419a01124910c91241940055073203101410c3141b713d790503b107b1101100504b1443101ef416f41af025102910c09 0x191426de5d5f231d3e9001dff6fff2c203df966a5d91142616c4180da9a940fe8e08681773d8cdcd35d2e6d021a0bacf9b481f853fb6fa5d71514020d1817715f0e64415c41f20000014fbbc6377bbc2c97f01088849013f98cde0a210e00251000b65111106600000067f713bde106aa6001f75c16c0000018888021dddde4222815c0000018888875f7750591eeef0622220842b339d494acba1c01d6f2f1b70826be7c27e2382772ad221d0433dd421a7008200f51a269e94475e8212c00c029e33180ae11ccd4bd2f024e62695db1178005000effe34f4c88b5fe9c00e7ab1852188bbf62dd877000087fa83b005ae86680d0a30e77c74018d209fbb83e3c15fd088536b40a17a73a0974fac6307a9ce825002842bfed7febe2280142158694466988e0c906f24a3 (by decide +kernel)
theorem h14_43 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_43 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310)] 1 b14_43_0)
abbrev t14_44 : Nat := 0x1930345004f01c3103a3428242c1c3003c122440b8018902e003c20
abbrev c14_44 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_44 hosts15
def b14_44_0 := c14_44 56 0x91c10890170c8bf34c91c19891f46c91eebc91bbe67fb8c88c54208f8efe108a1801410421080902110d1790b3f083f83331112289e0c38281e0a302a1560152052eef0c08c108a14d0105f7a62781259125890e17061f010c608d3b0d81c3290151091f2285418111811a251855046f0485007804000c94016f018500d54225 0x3e7495d9689a266d7c350dc2b267970283278c79a750cdd278830000000000000003e8000000000000000febff3ff4001fe00c7db082775c51c222f3ebd2a0a463289ec58fe62ddbb1ccae12dcf61aea42bc18fe0197d7bdc82226215f56f009900057510edd0000a2200000c51119ddbf00abe020fbe0ee0b641ffffd98d0b7159ce2338425d8fffeb072a001e43623cbbeb3e1dc010211ecffa0dc0cc1f33e8c861e80383e19e1fb077d13c08e223989eff50f75ed49ef84769ffa001e98f03060f4b3e6070ecc31029410f8f670607a7c1846c58b61077a725c2182390000000f6f0082407a963f3101fdf0f610d5ac764e808bf8796b43d07838307232f128fb1240af8294447f85e646c2290057a3b827eef03d0dda003a4015e0fd200def0c6286a0708d8e4a3 (by decide +kernel)
theorem h14_44 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_44 := growS level15 (certifyS [(0xb9a8d7c6423150,0x7698badc021435)] 1 b14_44_0)
abbrev t14_45 : Nat := 0x5d0351004f00c3102e102e043c3c2003c130822b802b800f103c20
abbrev c14_45 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_45 hosts15
def b14_45_0 := c14_45 37 0x8c8bce7c45ee4d49708e27b48e25ce8ff5047df11681f672017704310049447fce194024013f018540bbc419903c9c70335cd08b2289c415641170c3448104b1621d023120952491108511054041000f2c00fb10095005 0xd036591106dad250819964aaee8ea4968d03d53c7b24b65f11a3f8f50b6690043bc03dd8b334fe8cbb03a881155ab31940df655d0298495d3726a5f60e0442ae8000002cc000000d4422200cc9479ddde09a200000000016436301088882c81000006e234378deef0b65fd730dde332fdd518d20f79f8614b02dc95988e1c810403d23d47de882136f3ba4454c099b4a11e006014e15a5dc39a6b09c09892083e15e023e391cfee117dbdaad508bba5acd01fe051d0d3115fb59a50ed9efd741cfe4c118009f3c5dc0d640a34d88a4 (by decide +kernel)
theorem h14_45 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_45 := growS level15 (certifyS [(152,0xdcba8976543210),(96,0xdcba9870543216),(50,0xdcba9876542310),(0xdcb5938271,0xcd5a3216b49870)] 1 b14_45_0)
abbrev t14_46 : Nat := 0x1150311004f00c3102e302a043c0c3003c130c20b802a800f103c20
abbrev c14_46 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_46 hosts15
def b14_46_0 := c14_46 24 0x7fb8a48ff0506fb3980f078011902e145911d09302214133442122470cc18b70c31931001d08082904290181110500cd80bb82118255 0x283bc3962df8585e7d1e589d344b5d66b842a034ec1ba341adc5c1b2f0434d0fc2daaa9fdd0ef81742bda5cf8094bbfddad603d0044a3e08292be5403d8001b30c9ef0ded2299103fba194ab711c29724c6212fd830a743f7200e801f8259b72c450464d02e09295fe0721fa27cd9c39feb4f5ea22d38e3f90f40c8703aea4 (by decide +kernel)
theorem h14_46 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_46 := growS level15 (certifyS [(0xb7a65140,0xdc7698ba103254),(0x98b4c3d270,0x234a89065bcd17)] 1 b14_46_0)
abbrev t14_47 : Nat := 0x1470311004f01c3102e3428043c2c3003c110c20b802a802e103c20
abbrev c14_47 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_47 hosts15
def b14_47_0 := c14_47 81 0x7fb8a440cc8491f3348ff4f26c0c347c21ea3efb6c6a4c208f8e809027c8611a1c8f89f07f52326fb39801a2f004690181413b40050421051f02110f07070f08094041b8439401eac3c4818681d901f023b0631221b101d063f0438011a489a289d083708350a3100930c3088110e310d314813015992159211931391135115d0166890e5f0083ce01c1431b107704430fc0e340f3202102e100cd80f38085249920951105114104a5108582a904c91c151835 0xc933a5c4797825da81dc63835eea324105027c20dbced1ab100f62691087bc285f8b3fee11452a630b568ef24f2db7d551ed4cf7130eb523a7a11163fa15807d8c7388883db8b08006ffe44f93dd5012c7868cd1f30fe1ec7f392f73a446a047fff380107fff01eee6944391c64f2a9ecba035ec916e40377993684422215c442f77bbc28ff67c0002198c444198000000d544277400028c200000d54886776ac02cff778088a80594000001aef10e710ef05921ffee4ccf05b211100631598c362f125d80000003b890d6087254fd8ac3d0eccfd0dfddc1f1c0a80f3470018763dc0250488424ccc847086130ce1e423faaefc9008fffc013ec14e15867804fbbc93487680037add3857ffc0258001b323fe2c1ee0c0fcf0f70f97e86a5a440503de93f3bc3b0005efcc8b8fc475374b95c43185af521e81ff6000f793fc471c47da551881ed6aab286e97c025a9000d1422fc3077e08805f0202fa1df2774306f081682de7c62183be039de83bf99ffce511f7e47421cf0dc430d49b5fe00eccffb7087a0740030023b51029f0f4afff100ec0708d522a4 (by decide +kernel)
theorem h14_47 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_47 := grow level15 b14_47_0
abbrev t14_48 : Nat := 0x1220311004f00c3102e304c043c0d3022c110c20b800b802e101c20
abbrev c14_48 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_48 hosts15
def b14_48_0 := c14_48 40 0x7f8b8ff09827a3b42fcf0735340abec26f8f025bc410f3013f34c3130108110251894751ab2111201945111211fc8384010431b0c30881830f400580098081404180f3018140f320310141c03b1009004910050085 0x2b90878ec84698887d310dd839eeeb926502d06992fad966e627dffceecef3d3105010200c53c430b3dcc03fa40f172f08960e3681434ec9747764317303bebfc948002bf7860211110595d90fea26f02ec56b7d4b47297466bf03310c3c3fc18e95c91207f4d8a2b3445e61b6de1efed3029594a28629af5617ea57f1c221b076d16b88e42c23c876f77c570e400601487183fda02580116fe2cc7f09206e2f8661dde021bc49e7801dc7fc01584608f86f0000870fd00add475ea1c8008029682e82b0a60350dc90bb0ae418ba82ca4 (by decide +kernel)
theorem h14_48 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_48 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_48_0)
abbrev t14_49 : Nat := 0x1230311004f00c3102e304c043c0d3022c010c20b800b802e103c00
abbrev c14_49 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_49 hosts15
def b14_49_0 := c14_49 50 0xef0f1c3b468f8fc0ff0b6880b40735346f8f0368b07abee440bb013f6a53c234c3b8433c43af472ecfcb2f9c7747aff043d12b481902911211fc835409840108312811096e3014c7088150af201904114005404180f301818009808111012031014100494137800502311005 0x2b1a400ffffc48341067b40d85f06fda587dcb03bddd17424667b4ec998271e2f0fa2831a00078055fff9f3eb807bd8c1c1dc89681590ec8d7fec9624303bfddb95dde1643b340544442c980310888491a1fc46ef05354c0007ef782efffffdedc00ae11100569562a59f1fa5d68b45440fe612e0ac3fd2e3be40ff27a4a0420d7f47ca821b8f4b23c08fd4000003dbfb540bc04ac0af52bf8e110d480cad4447dd4ef0c1e80af8f41d921b8f944136b0e6a844b680328026e4eeef01ff2f23560f5fe98018fba06d5508fc67090c62fa9670ec404e3fc414e199501980103e6bcdbc3540b001302bfdf6220720000fc00011f75076418ac942a4 (by decide +kernel)
theorem h14_49 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_49 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_49_0)
abbrev t14_50 : Nat := 0x215010e008d0043202a10310832043c03c021c01a40384016802d00
abbrev c14_50 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_50 hosts15
def b14_50_0 := c14_50 12 0xc3035a034b031e030f038801220111012451123708210405 0x477c0000002890800000049fef0000000a222200000014400000000002c800000000002d800000000005952ccb04b3c997c03fb3c044740002300007e414902aea4 (by decide +kernel)
theorem h14_50 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_50 := growS level15 (certifyS [(0xb8c75342,0xd78a9bc6325410),(0xcbd987543210,0x9bcad786452301)] 1 b14_50_0)
abbrev t14_51 : Nat := 0x41d0345004f20c2103a103a043c1c3003c123c02b8038800f003820
abbrev c14_51 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_51 hosts15
def b14_51_0 := c14_51 58 0x81ad4891e5288c7d3a8e265e8e28ac8fe4a09017e281adb488c06088c0708e284021421e013f1c170d171101021170c30f0780053205ae038f03f0ab52456245444590112015001ce4031f40db805110db50cb0085506310e320211067046100eb006f026124d181b110bb4011042904a143254425522510090449113701410c41 0x2d4c121992a331aed063981d45dbbd0f953f8fdd487df6f396f9f78b20e45bfe209747f71c31ebee0b07eb3ed31db37507a978a79012066f0f8f0f161ffcb993ce828b174a7f3bf5ea43c1bef13ab70fed92077f5a53de414c0e4b5d5a37381057659188805b988bee67c02a89000290000001a8880003188882aeef302eeeef0332f40ae000000c7bbbc0188888666f748590888230af8732e7672ea16210507e70f0fd83df42c2c0a11df8eefe708b4da2761be23bcefbc494a00eb646a8b71140001f06f7ff872bd40250b207c3ffff38047bfe402b800322ecd857000361ae65943d1826c2bc001b93117081e8003471e88f60c71f0e400010df8211a7581e06e85ffdc81f960011c0f47b800437ee82641e228abac903993172c0dd002a3ff7300e408c73430a4 (by decide +kernel)
theorem h14_51 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_51 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_51_0)
abbrev t14_52 : Nat := 0x1450311004f00c3102e302a043c2c3003c110c20b802a800f103c20
abbrev c14_52 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_52 hosts15
def b14_52_0 := c14_52 26 0x6fb3989027c81c3b227df0ce83c3b4013f40050f07c09b029122894041d02b122110090c2155215921c0a380e300f300bb01810085114102a1 0x3951e6e898c2123090750935f9a0765ff8a047c884538c1afd4b40b2064c194b0f318f8121fcc211100b200000066ce65b955601662679aa08e425fa00f052df1cd043ded9917e0fcbaffdc3700607f558014704788d3e630ff72bc530ed8089fe2c508a25fbee615a5000000f63fba148000760006c1900000024f2c33040f62e4adb80a4 (by decide +kernel)
theorem h14_52 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_52 := growS level15 (certifyS [(0xdc96a342b180,0xcd13607952a4b8)] 1 b14_52_0)
abbrev t14_53 : Nat := 0x1c50311004f00c7102e302a24382c3003c110c60b802e100f103c20
abbrev c14_53 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_53 hosts15
def b14_53_0 := c14_53 46 0x7fbe328c591e8ff46491c0de90287c91f3f48ff5728c8c5e91f3e87fb8926fb3aa6fb3bc01c3d8071708110221431b04090f0722451245114503410181872c008011c0ab81c9bab0c314d114b124d514755d2143331531018563219601d110951151023f0429001efc00dd04f5 0x110018d7fd7fe281dd7fff10027ff801cfd79c07abea083d4fad47d83d696ba7383fc82b2b579880cbf3de3d8bc195d6bc8a3de9ce9632c1c822ee810bb0e68d6e82d947be57fd90e4e17e9cf2e1dce32961b66262044c8bb5a926d7eb9ecb872f163d32409bcd33edddd010ae800000355ba44882013d44226efbc28ca28220d54886776ac02cc00080198000003100032220000c54ce69118f8572b1ec46f8053fcc01172100b2227fdd1be0164800000000288c840002b742dc59cd189c6e9742817bc3728922e4b092100671a312454474d742750ff703c361cac5c7b839c74b529e22dedd5a0d463fa7c1c84efccda04912d4bb6411e00008db75b0ad66b35e1c8b000000f41026e8aca4 (by decide +kernel)
theorem h14_53 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_53 := growS level15 (certifyS [(0xb4c370,0xd34a98065bc217),(0x98b7a6d25140,0x2c7689ba103d54)] 1 b14_53_0)
abbrev t14_54 : Nat := 0x50d0345004f20c2103a3032043c1c3003c103c12a8038800f003830
abbrev c14_54 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_54 hosts15
def b14_54_0 := c14_54 63 0x81ad4888f3b281adb47e235a7e23fc91f00091f5b08e27d881b8e28e5b18613d847df0ba08211c17021110f300fb401110092021c0cb70c30f07e0abf08bf06302611241c04560453f130aca6008292025025078010c24070f4325001ce4031fa0eb8011201140db900110db50cb00c520090445110104c101c10541039fb0103f04098025522501450100e418370845 0x4fa70aec6ed471ad20fe0aa89c5db63668fa651585104f55764f6a4de529961194e47de06f9a0800df5fb3ea88402feb07c5733daafb7a227f0759a792205ad267abffd93ef8d39edbdbc9aec791459d7b67c17b66e838bd582b96811c473eb78616f7c28718a581710fadcb000b29110003566685710f705b444441680000019800000199fecceef04922ffdde0020b23110010aed0b7bbbc0ccbd02ba79eeef34a69744c8214efde22f0f6ff7900cc4c8214cdb1521991df70b56df423b024d2000000f78d5312c10ff6de18608a9418f30e7fa3c00404769e012f14cff0d4affe000ed2803ad636e7344571fdd41a91df70b7ab83a0572110e437a75007abd40250b207f7b704a0f34eb3a23880037e088ffffc001bb8047006e9eac1c0e4c17e461c8f61096004c7bea340ed80affa03f007e1b2011e16454e1cc68b84e5fe40a40729034ca4 (by decide +kernel)
theorem h14_54 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_54 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_54_0)
abbrev t14_55 : Nat := 0x5150345004f20c2103a302a043c1c3003c122c00b8038800f003820
abbrev c14_55 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_55 hosts15
def b14_55_0 := c14_55 53 0x81ad488e25bc81adb491eebcff83ef8b7e22b8040a2c0211c0ab70c30f07e0c302c129769ce0a302a1440560053f13031f801540db0085506320211073042100eb8041006f026110db105f249110d720155245819110bb401100bf4105c005522510090409014111010557084105370821 0xe5103ab3906524e4ff360081d8e1601f07d16c2e4972cc4b4c88331601176d37bd3b902652777b2899667d3fa0600005fa000ff3dcc48cbe474049975811100520e000b3a0215561de1645210010add0bbbbbc0ccbd02ba79eeff24a6976008108c6deb06efe4a05600c0f81e3d19dc497a585ea1eb24b1cd9117172c2ef424801ed91aa29c45a7ebdf10ffbc7ff7808b81480565dbb0a40bc01486b99650f4001717e6c2bc001be3f7bc03b1ea412a103a841d95c05801dc011647707a0ff2888d6988b60c71f0e400010a78fb086e161cd2076f4a5bd03dd60200a1ef741320f11455d6481cc98be606edabd3867c89f121ba00011deb8720d500008c0709234ca4 (by decide +kernel)
theorem h14_55 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_55 := grow level15 b14_55_0
abbrev t14_56 : Nat := 0x8110345204e00c3103a103a043c1c3003c123c00b8118800f003428
abbrev c14_56 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_56 hosts15
def b14_56_0 := c14_56 30 0x2cd9642cd7b421421e9c130d172e072101048901810c81c0cbd0c304c120111005811f021150cb10e310b304a140ab00bb04611521401104290165407b1009 0x1f025d620b4db6448838b6981c96979159302710febdcb00b611b102dc443ff7b6c02ec8444019a791b3c65ac9764c5ef4373ff7400de844577388bfffd5e9e23dc2fc29a4b9e23a22d2175206f53d6177a127004f172abcb08aa82db821f83fbf80398001b1df9ff0dcfffb05a046137f4126569b081c86892800f56f800ae6acb3787a04da110e400008e259b4ca8a4 (by decide +kernel)
theorem h14_56 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_56 := growS level15 (certifyS [(152,0xdcba8976543210),(0xc4d270,0x24ba98065c3d17)] 1 b14_56_0)
abbrev t14_57 : Nat := 0x9110345204e00c3103a302a043c1c3003c122c00b8118800f003428
abbrev c14_57 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_57 hosts15
def b14_57_0 := c14_57 47 0x8e25bc91f54491f3948e276c7defae300bce0d170211813b2e070f07999bc39bd08bd093289174730849802550d3408510db50cb048910852491208d90a350a310e3202104a180ab018100a50561401104291025c06b026143210165407b10094025088d 0x113f467110afaf928835dbdfe50a749d449ff4b2000b000e140e7f6cd88554acf1f519fe3c61d3d12aee21a7f0ba9391365117597b4440001abbc0ab12ff0af2aa780e55885d088802b4f22b38cb592efffe1f00f6210edf408bfbe000002395911fa0f47911080ed18f934544782d173a7092d91d5fdc453219c1680eff84395ea012dc2fc290000016e8d24e41d93bc3b06fc2790b877bf882550840843b8003215f3070e45c27d8375efb016c000d83330a0dc499470e08727807856000002d177bfa43b00284238dd061bea72ede1d8136844390000239a01e16fd6001b21142ac1a926a4 (by decide +kernel)
theorem h14_57 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_57 := growS level15 (certifyS [(0xa4d190,0x1cb408765a32d9)] 1 b14_57_0)
abbrev t14_58 : Nat := 0x150391004f00c3102e102e142c0c3003c1304a0b902b800f103c20
abbrev c14_58 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_58 hosts15
def b14_58_0 := c14_58 64 0x2020062c3fc220311c3068c21af6b0203116056e481057840c090f07013f80113c434c018041120124294c11c09b0181d093509bd08b4049d0234421c0a32021413340b3403b400563096289b0c312816411448104e124918005ad079e031e43110110059c430c8101412b47ab43ab0704492409062906910c3146091054ea0c2901bb02a102311009 0x109af7c3bf5bef531fdd940cf2429022d47f0ac0277165485bc1020867daa8f763d953fbf2c535ca5543ab481dcd392671de9a5b702f577eacccc16488936f00028a4215ddd60155d5681aaa8057089a04ef7785baa97f854ce85bdddd80bc88901484000019c570611ab22976e3dea8f10cffab00710c00004af5008618a15e1caf50094305f85b9d4d9a41ff18f029397409e000ca4ebd8c0f4fdd027e01e0538001dc7668930ff9fe0006b410cf7508780267861a607761e790a1f9cc8650d88f703764358b301c7222abfc41e1defceb831fa40ed411fd35852c8f5910e400508f81d84afbfcdd83dec4e09ff89614ffcbf965114069b0ac1bd00507a936840810429a23f2224b6701d087e24abbec3d4ea5d2872fa80c19b124a08df0414839fb007e25ad418aa4 (by decide +kernel)
theorem h14_58 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_58 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_58_0)
abbrev t14_59 : Nat := 0x170391004f00c3102e102e142c0c3003c130480b902b802f003c20
abbrev c14_59 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_59 hosts15
def b14_59_0 := c14_59 65 0x20311c2020068c7aa82030e63068c82fcf024b9e5691c0703057b2056e480c310c090f072005013f4005d0a350b340bb202180110181bc033c434c0180411201902e4406a144516049c1a3512364c133e309e2897123d4b0c3641104e1249180059e031e4311010e2110059c430c8101410c290c612b47aa47ab074641240984090691049d4621229911bf41df4251 0x9fffec013ffffe20815f7ad346d5f15219ffc26d508883d93877a03a4ad5c4c8a323ee8c4caaa94c538f3da3c13ff1893d78cefc88f341a475e21c3f929abeb941661ed8ffacdb5ac12aa8e7ae0666b4335560aa4ce5ffde20165210aeecb00ab00020066eab34d54c02b80000019844cf619ef42d9290829484412f98ce05ea420859484418d54bf6262242d8445015eeeec05e44480a4200000cfffff33333c2c8569a37e0f2977110718708a5b78b138864b0d3071051878101ccc6f0971eaa7503fe7f8001ad0429e92219f42119e187781daa50035008f703764358b301c7222b37ab7a1dfd2076a088ff104eda890a591eb221c800a11f03b09566586837080b416a8e1d020f5e6b90af8017fe38076a22ae13b20d787f8278b915568821a08d9908790b4cf4c238d3132e708fe5c64e9c2388486e0008e2d4f010e43806eac8a4 (by decide +kernel)
theorem h14_59 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_59 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_59_0)
abbrev t14_60 : Nat := 0x1f0391004f00c3102e102e142c0c3003c130402b802b802f003c20
abbrev c14_60 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_60 hosts15
def b14_60_0 := c14_60 29 0x8c7ab450d8b091af68007f0085013f10f34041100950b30181f0834c0170c344810c81ab0784092491e289400501410c314177503b1101100501ef0291 0x113131bef8c3879dc4297c14703ae906b8e816b9b0635b4aed43983997c800000530000b7000005b0889fdeeef05b2888883300000033fb89def08265211066aa97ec43be05d1110d06216715b8dd3e5d80180535dc273f4457ed98941effcbf965116a89544aa24882faff0f7c01a5e7447dfc16c03b802d74333e6801073fe4aa0c400c10fe84429d76b40a1eff70000011426ead880a4 (by decide +kernel)
theorem h14_60 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_60 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xdcb5938271,0xcd5a3216b49870)] 1 b14_60_0)
abbrev t14_61 : Nat := 0x9910345204e00c3103a302a242c1c3003c122440b8118900f003428
abbrev c14_61 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_61 hosts15
def b14_61_0 := c14_61 60 0x91f4d891b11891c19c81a80491c22e91e45291f5f891f44891f05891df448185e48fefd2915b187defae71a62011ac2205492e074405042d0c090d170211813b100901c858d0334821c421903b999bd08b48894011d0c3608d442946214225c3214561508555213f13037e521721110504590c65980365017550a310b302a100bb018100a5057141254361 0x1c6bebc609a3193dd023255b70c82e4e5d3fb22dbedf9bb61670fed655d718305c604f6291ce71e031a1973f91cb7d106951092c81b98af9d096aca953ec58ac6f848a8a413d8bffa7d804057f28ff09aecc950bdd6dfa047797d93211787c9edf73da7ebbbe7ea777bedd3de6f95bd27b5b420fc7b152fcba8023f7577815787722222205748426f2e802a8044c01998cd4555300aea21dba000145111aedbf00aa8880003599e15625fe15cc400018c883de197821753c88889433cba000846038f6fb986f6c1dd00e6a10deec08a0080fe05a753ea21dcd5acb8392a632f21e9386b261d9c06415cddf6001d86afe600f4a9884934479c9e21e422ae22ca6f116affe0007a0d3c556223df1bc24421d485df839fc8012c02280e17ebf08e5800780772152d4184541edc1686df7120f411dc148000760006c1998317e248b5d3b00f5cbfca30ee2ca9af84a4 (by decide +kernel)
theorem h14_61 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_61 := growS level15 (certifyS [(0xdc97b65342a180,0xcd61709b3254a8)] 1 b14_61_0)
abbrev t14_62 : Nat := 0x330391004f00c3102e102e142c0c3023c0304c0b900b902f003c00
abbrev c14_62 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_62 hosts15
def b14_62_0 := c14_62 37 0x816f4c3068ec91b82e3068b691b7fe3057d6007100bf018150b340bb80091009820032bc0312010e11d1a3d0abd12b20199e030141ab43aa4704d9023146110c19061962c9100504390c31110101b70689 0x477dbaae5e17bd867f2cef9fa227d0b65d0361e75de8df3e8787db54dd242f19de2d3efd48cce12dc9b6f4ffecda87f28c87e07e040002de000016c000000370899bc466f05b484412ff00005e420000c4ccbf7233bc2cc8800002e682dcc889019a56facc69569779e17af688bfb4c0a7802bcbffc403d4e067ace892ce30430e5f8efe207bfa6b0a5d1fd049047471e07de229cd0dc8e08eaea3aa0760020f82e7a2aa88fdffb1cba23d1372ac390c7fe70727596e067b4cec0351002dac70920ace6904a3 (by decide +kernel)
theorem h14_62 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_62 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xc7d6549382b1a0,0x671032cd4598ba)] 1 b14_62_0)
abbrev t14_63 : Nat := 0x2190115008d00432026102a0832043c03c130c029401a4007803c20
abbrev c14_63 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_63 hosts15
def b14_63_0 := c14_63 29 0x8355f4c3bf8658b2888c7c1006880558c809d40601c9880572b400cf8e007f10f310092593d40f07d6b3d38b221111111105100d2241034124910685606120150c890014da 0x24da28f9612616e2a85f263a81687833dd3e9490d52a8ae2b5b281b5bf6868bf5ca64be8888000000511526ab80026cbc65520009e2aa4d55e80550887f76f605399ab5999102a88889f3bbbc1745111106a8a9f71335c165fdde06442616d3bd0859b464bb5044c4804550b727ba093163e14144581c0f1e4432d453703b5d2ceb22893c88a6f8761bd6f26b1242e22710ef780607608b390c23076c5019e41ff097ed0e11648e15c2aa4 (by decide +kernel)
theorem h14_63 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_63 := growS level15 (certifyS [(0xcb8743,0xdbca9786534210),(0xdc9832,0xcdba8976542310),(0xb4c3d260,0x234a98705bcd16)] 2 b14_63_0)
abbrev t14_64 : Nat := 0x350391004f00c3102e102e142c0c3023c0304a0b902b800f103c00
abbrev c14_64 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_64 hosts15
def b14_64_0 := c14_64 85 0x2c3fc291b810911e4a91c2d23068c291b82e91b80a91a6fa91c2c091b7fe2030e691c0ec20311627719200691057840c090f07200500412c013f00bf40050181c12b801110090c81bc033c434c012101804112016421a0a1d0332031d02b2029e289468180059e031e43110110059c4301412c210c612b47ab43aa47ab07066104492409062904392491461102314c210c310e21c31f46091054ea0c1906190c2980e150df240f40205962c9413740b701b704b14429422101af02a1 0x6963f59c7a19090aa0e2b29c9cd4962fcea017326c8c987ae67d0a76c67dbd190461fcd4517803cdd0ac3cd22f23d41e7756c1f5fff9fe20007f807713b0b8b3a39fb889fdfc6e921b67ef129ede96cda77a6c57127ffc1000001f3fffe3ec3fffd800169800ef59666449b542179e741e50a44a691416c0e1216e00000ae4449b7800145210aeeeb00ab00020066ab334d54c02bfe000000009e00000a4000000ce0000006a1133776bdf0b62c6200c48400018d54c03eeb342dffffccddbc0ae1114057bbbb017911102900b080000334ad2c232c452ea71f179308e94e18dc3d8000425d9e1a1b80103f87735121f8dc26276117e9908b884766f56f43bfa40ed411fd35852c8f5910e4c100275b45aa0de90ca0ad470e8107bd89c13fe9ac29e005ffd5fcb288a000000c4069b0ac1bd00507a00f44541fae77bf007f8bc704ac45cfd1bd03b24cff51011c98063007bfffca01b9505da607e2d4a050e449577d87a7535903500107fffb90037bc03e38622941b9541da5000000f47a26ac1cb3eeaa41df7ff28ae08ff9a8474c40688761007856589b1fc3d003da970520ed201e0ae2caf9a04a4 (by decide +kernel)
theorem h14_64 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_64 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_64_0)
abbrev t14_65 : Nat := 0xb110345204e00c3302a302a043c1c3003c120c20b8118800f103428
abbrev c14_65 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_65 hosts15
def b14_65_0 := c14_65 49 0x91f43c91c19c8e25bc91c20e91f55091f5ec8e276c1c530c572011100501410f070c09813b70c3d0338041d02b02c1d093d0c3848144210c210fd4ac30d340113c1302110c812f4311013c0712012b472b1704492409802520cdc0a340e3202180b304a100bb018100a5 0x181ec0629962e01c283bb17197f01d45a7102d82f4ab4f9263307d4f2326e79537268f289d81de25f5ff0c3ff58518be3bd11280ffbf5ae76dd0ff965604508814c00000198000003112000063907d76e600555bbca24aa015c340aabfbbc2c8488002a3342d97f878bc727cbe0030463d7ff01bf4fd12e388fae0f556045d22bd6c3bb85f85321807a03d274d9cc3bff5e7e1a9f4211801180095afc22ff5821782398671e1bf6ee4831e86c8530040877be439110ef93c27ff9c728222e35f84e06a1208f12606769ce88aba891387633dcc2d8003255cb6343d1aae616ca734290000ec000da658341a8a5 (by decide +kernel)
theorem h14_65 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_65 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_65_0)
abbrev t14_66 : Nat := 0x100b2344004f00c3103a103a043c1c3003c103c12b8018802f002c30
abbrev c14_66 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_66 hosts15
def b14_66_0 := c14_66 17 0x2cd8f88e28b021421e401110090f07b0431101909304610c4110051201031f50d3201100c5 0x3984341146f7ecd53fd7c20aa597aeb0e4c1a7bc1a63ffe174000000cc443ebbbbc10ba9e262b9c1a65d0d88f881eae13029ae98e10e892ce48530e5ad6f43b08aee9fc907784b8d7e8125fd3ab0388b004410210a85943a60a5 (by decide +kernel)
theorem h14_66 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_66 := growS level15 (certifyS [(152,0xdcba8976543210),(84,0xdcba9876453210),(0xdac795846310,0xa7bd54c3986201)] 1 b14_66_0)
abbrev t14_67 : Nat := 0x104b2704004f10c3103a103a043c2c3003c103c12b8018802f002c30
abbrev c14_67 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_67 hosts15
def b14_67_0 := c14_67 25 0x614f1e614e7c8ff600611bdc0c0910f30d170211430f0f07326f6c8e13201130054c0102210c21406b402f1009003f146500c5044d824d 0x19d626241c5d9f44a83701a3d572a6e9ca502b10f3f7a86ee772a058d01370fa687322e0d110eb837782c877c03384829a220000d7fffab000402ca222205dd601753e60aa925dcbbf9304600100a6a2d0a437ba588fb78927ffd80077b009700e5ce9a48f02481fd81595bf4140f40bec0af2ec9f187bf078e69a23bbb20221df2fcf606e08c59a6ea3 (by decide +kernel)
theorem h14_67 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_67 := growS level15 (certifyS [(152,0xdcba8976543210),(84,0xdcba9876453210),(96,0xdcba9870543216),(0xcb96a3d180,0x1bc3607954a2d8)] 1 b14_67_0)
abbrev t14_68 : Nat := 0x11112244004f00c3103a202e043c1c3003c122c00b8019800f002c20
abbrev c14_68 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_68 hosts15
def b14_68_0 := c14_68 40 0x717382001fa200412c70c304810f0766cffe83bf13999bb0c308c140db50a310b380ab008520214067042110730077804122c9401111011005086108a101814101c00110090231026140af800502a101df0251 0xdea10aa8d5b80303c187800000000595d90fe5def02e84480019eeeee220f40ae9ddfd8566e65d3e9befe1ee7b118787edea012ca23b658af3a8498010428454687c09641c19de1fa0f6e0b432805807ac35402deafb4a68228db1615c000d95689c50f4b81d85a3bda801be4dc28987fcd89abf445bc13fd08853004fc2d002842b91c0e021e8f580903925bec2b8000427e88465c0b706621eeba0e7de01f1a0afc6d59071170983a0cc26e9aa0ca4 (by decide +kernel)
theorem h14_68 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_68 := grow level15 b14_68_0
abbrev t14_69 : Nat := 0x14092344004f20c2103a103a043c1c3003c103c12b8018800f002830
abbrev c14_69 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_69 hosts15
def b14_69_0 := c14_69 36 0x8e28ac8e265e8e28423071b68e280e30739c01c1110162f58880db10f350e370c30f07203112018c1702114321001ce4031f900150d320110cc150cb0465152104e10561100900c504c9044d11370145 0x506f87b7ffff6a03ce059ffffa07dff01418ac2bcd64d3a05b9f75346d6ee64cc1d87f2a169a92b0e5dc73582cb01bd913d24beb2aaddde80859120bbedbe0a2bbb00044410b6ffef0567ffb5dde126a81fffd5de16f77781997a0574f631fcf6d32ed1d4dc2908f2c30100776000e76e1266bfdd003f2bff8003b4a00eb854b8b61175aedf80ee00010dd362158bf32686e22a04a4423832137db08ffffc001b81d69f81d8a0a76207e23b20be1fe96e58f5117fee21e07b262e581ba00540d472290a4 (by decide +kernel)
theorem h14_69 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_69 := growS level15 (certifyS [(84,0xdcba9876453210),(152,0xdcba8976543210),(0xdac795846310,0xa7bd54c3986201)] 1 b14_69_0)
abbrev t14_70 : Nat := 0xb60391004f00c7102e102e34080c30234130480b902f002f001c20
abbrev c14_70 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_70 hosts15
def b14_70_0 := c14_70 18 0x91b80a919e5291a034005ae4013f00412c40bb12011005041924890221024f00850141039b01810061 0xdc246704a186d8fa811961c6ec3eb34bc7bd8410b17fff766f703db78024422164480000000288004fe77bbc2d9827d03f8eccbf8c6f10076f4dd51b223ee24c22111478b60a03fdff5000dc8003a77071232097aeaf84359121fc338e10240dc26ead880a4 (by decide +kernel)
theorem h14_70 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_70 := growS level15 (certifyS [(152,0xdcba8976543210),(33,0xdcba9876543120),(0xcad564b3928170,0x5a3c2104d6b987)] 1 b14_70_0)
abbrev t14_71 : Nat := 0x54c0311004f2083102e3022043c283003c110c22a802a800f101c20
abbrev c14_71 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_71 hosts15
def b14_71_0 := c14_71 33 0xaecf90f54ceacffb8b50e414611aae8d508c71dcac113a0440bb8031fac3f0eb33012c778c110d470083c8552b512f9111081948110211070f85011009014104090049107708314005 0x24cd2d9523bc8bd1e5b06d9a5e6d816d9ee2b806da5a04b037408e44f17347dbbe49f7e0c40f3c803b32ba0c8c05c9ff181ec43ca68059603b001c51c185bc712189059110dbefbffc2e80000031300040edefe97e165f59a10df23c961912ed922d643f6ff09818834b6caa81fd335615e9b07eb788f62b825e2000001efc704831d4fc12bfbc485f6c3203e1f801ede15b46e1275fc9401c955c07e1d800bc29fbbda41aa00011fc0076414d0388a4 (by decide +kernel)
theorem h14_71 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_71 := growS level15 (certifyS [(50,0xdcba9876542310),(0xb7a65140,0xdc7698ba103254)] 1 b14_71_0)
abbrev t14_72 : Nat := 0x15092244004f20c2103a2036043c1c3003c103c12a8019800f002830
abbrev c14_72 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_72 hosts15
def b14_72_0 := c14_72 42 0x8dbfda8dc1be8dc1c0efcb8dc22871861091bcee91f00091f5b09023589017d47175327152d66d7d2a01c47a0a2140eb202170c30f0750371a51131150cb200902650145206519411921151102e1054903611009041900c502d1025530b3a8813b0231 0x526073fd3b312e2840d9f8ce2c4ced2d83de824b391c441f6c3deff0ffeffff1013989bdebc54a3b3b12a17ac70b4e49dca0b4fba9bf9d05b9a38267d0010110feeeef00f31431324885d2034f664c55d918885e347dffffffe02d00001ddb49178b714932e07f782c6777dcd3d24be864e000000155113b3333c42cf3302b087fc2d82bbb819d553f7babbc2deeef0332f40ae9f01ecad7765d8987bf400924d1a917a23c0e0a46b1140021088a8830888e000ba00074fb717c87bf129ff34450005cbbff0003f8ecb7e07203a1376186e004447640fc3fd4dcb1ea22b426124391aee061ad20077004c27aca0e8a4 (by decide +kernel)
theorem h14_72 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_72 := growS level15 (certifyS [(84,0xdcba9876453210),(0xca9721,0xdabc7896543120),(0xdb86a2c1,0xb1d29678543ac0)] 1 b14_72_0)
abbrev t14_73 : Nat := 0x1470391004f01c3102e3428142c2c3003c1104e0b902a902e103c20
abbrev c14_73 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_73 hosts15
def b14_73_0 := c14_73 13 0x91e31a91c11491f45491f42a91f44e91f46091c112013f014104dd14d500fd02ed 0x176f369a1ea364b0902008ef829f2d5e5a7d7b7ffffe4680021dfb5282f93e5574c4fbb7d9264a5d6f883bf84ee03ce26d7d5681e428ae909e61f62b02ce669b77a0166278fb3d5d6a5f7f0b0c2184b03d2df6a11f007e986a0704eac8a3 (by decide +kernel)
theorem h14_73 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_73 := growS level15 (certifyS [(0xcb86d5439271,0x5bca2618d34970),(0xbac954738210,0xd9abc236457801),(0xdbc795a4836120,0xb7d453c19a8062)] 3 b14_73_0)
abbrev t14_74 : Nat := 0x1d0394004f00c7102b102b14280c3003c430422b803c200f102f00
abbrev c14_74 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_74 hosts15
def b14_74_0 := c14_74 67 0x8c6c248c7ab88c6b881af6b020311620311c5bc52691af6c30616091c07061106e50d88c91c03c2020063046cc7c455e2b2cac1ea79400d28e040d0f1321012011013f4011412f40afa00d0181f083bc033c434c0180411201628962c57123d4b0c380119e031e43110110119c430c8101418c2106910449240924058405c205460530d568831b035702214609842941f720803004b58285404902c9 0x218a89997d4d57ea9067eff81102f6fef7a05863ae002a0f2cae40aae62b55f2492643debe51aa280c2ced9f62f757b18ea9a789ec8c1e71b666e1210fb78be208a4191c407d7ffffe1fe7fff6c7b4af011094e9e9fe7b870007805891fda3ed67ef5af1eec8139faeed0f4330bf31d5709337c2a70f46770b2c8bd465da2cb1fdf138000c9669c4ea95cc4de42e51c996066242dbbef0aa222c4450442bbc4a4eed57059bddd80bc422680cdd4de9aa99057000000330898ece78005b000043e780017b3100031aa98ec43b585b10d0421114057bbbb0179112029080000338b0181bea332ee32d07f0f59ee7ec810cfa108c4005ccdc24b3ba77a1dfd2076a08fe3584ecaf3910e400508f81d84ac3b0a81b851101ed88fdfb250c40d7614c17470b787f8270be43f0e11d0dc30c0ed413b040ee9003bc90ff00105802a1432a770238b661580f60abc2f8624c3000000f7f389f8088bf476ca7445f05d050df704c006a06ead884a3 (by decide +kernel)
theorem h14_74 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_74 := growS level15 (certifyS [(152,0xdcba8976543210)] 1 b14_74_0)
abbrev t14_75 : Nat := 0x1f0394004f00c7102b102b14280c3003c430402b803c202f002f00
abbrev c14_75 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_75 hosts15
def b14_75_0 := c14_75 29 0x8c6b82007f0091013f100da00d3c431201f0832101b0c39e0310119c438011031b0653201102570221014140fb41bb040d4041804d0281032f4201 0x8eb56d1a72cd9dfb70f32f9000000a600016e00000b6111240ef000b7f911c00106aa63e2171816e222200cfffff33333c2c919978310b0e8e3280b2e89682e8ac490639052caf3910e4bd1f8a5424cff1015ecbfbc06f000677d780ad8003afdf000001245637334c47e005c18fe7e7c24f65074759b606afab0a0661c702500004206e98a4ca3 (by decide +kernel)
theorem h14_75 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_75 := growS level15 (certifyS [(152,0xdcba8976543210),(16,0xdcba9876543201)] 1 b14_75_0)
abbrev t14_76 : Nat := 0x18912344204e00c3103a103a242c1c3003c123440b8118910f00242c
abbrev c14_76 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_76 hosts15
def b14_76_0 := c14_76 25 0x91f4ea91bd2491f5f8424f028562472e07444115212edfae01c85810090489018102252b651460cb04294141017500d500a500bb05654051 0x1e1351eb2167db203ea3b6da9ad6e90eeaa16924183db4f67634e0e6812900004f15036a73402a8f6802900898033be21e2021c15e41ffedcbde0bbbbbc0ccbd02ba791971798997455d8461cc98bde86f8bcbbf8c45fabe6e0def2708fc046002024ad6ef10408e0885fd0023b650e8351169ef69443f00f705254d406e623e58b050d116435b8ca8a4 (by decide +kernel)
theorem h14_76 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_76 := growS level15 (certifyS [(152,0xdcba8976543210),(112,0xdcba9806543217),(196,0xd4ba98765c3210),(210,0x2cba9876543d10),(0xdc97b65342a180,0xcd61709b3254a8)] 1 b14_76_0)
abbrev t14_77 : Nat := 0x370394004f00c7102b102b14280c3023c030480b903c002f002f00
abbrev c14_77 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_77 hosts15
def b14_77_0 := c14_77 21 0x911e2a91a01891b7f000610181412f40af0c81120111011011ab43040d07130221048504250141028103cf411f 0x51a28b5cb2dd825d50ba7adb27248a06f13fba458635a78d4deec180007bc00002d844c5e33c002d800021aa9918dd5e05bffffffffc015d2d4ce82f19cbbf8d613ebe03950f411eede58474e20fc9011f8b780ad24bb1fd212ff78827f6615c4222f002d00d4faa25a1cfc78805e058bc86ca3 (by decide +kernel)
theorem h14_77 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_77 := growS level15 (certifyS [(152,0xdcba8976543210),(16,0xdcba9876543201),(0xcad564b3729180,0x5a3c1024d6b798)] 1 b14_77_0)
abbrev t14_78 : Nat := 0x18a22311204d00c3102e102e241c0c30234110c20b800b8027101c20
abbrev c14_78 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_78 hosts15
def b14_78_0 := c14_78 27 0x91f5b401ca3050b340bb628b0f07013f4005d10194430141c4118201800984478057708b045902310c0920cd1109221102590c1102d504cd 0x8f59610db25d9a3f30e006acf19bc16521104aa8fffcde8055dffe065fe215d4ce81aaa8057000000337459f89c7e997ffe976983f2cb50b41ee90e7f707fa711d701fb4cb415ed295306ed02d056cadd99584512da582e44bfe6f45f111dfa59a60ef88ac1ad88bcd81bda623896634d208fc4a57b0e6969a3687acf24870e7f08f48d08a0ac5086ea3 (by decide +kernel)
theorem h14_78 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_78 := growS level15 (certifyS [(50,0xdcba9876542310),(152,0xdcba8976543210),(0xb7a65140,0xdc7698ba103254)] 1 b14_78_0)
abbrev t14_79 : Nat := 0x8a30b11304c00c3102e102e241c0c30234010c20b810b812710340c
abbrev c14_79 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_79 hosts15
def b14_79_0 := c14_79 61 0x7a74e47fab7e91f19691a71c611090816f4081805491b8303635a413d8283c432c470f07100521010241413b40bb100920b0ec9c43907304316bed4e0e389c10f3808140410c1151abc1abd1a3d0abd12b42154491441912118211c015440d6481048922c720310c81a411249164119201230f4485800911bbc0730141004980f301818035061d 0x74c0fec21db221a3ccdfe88ab7d894223d81e3562c4d31cb0aa16dc9a32c00f888327fd51acd1ed22e008f3f345acec3581cd1e5877c1dba43c8e59ee3a61796e93d0a5fe0ffbffc555482c8bbbfaaab8298a2021087002b7779003310e00520026eb8334907c2b800021100000332ffddf0000a205ffd733a1455203a640000c45ffd9b55c14ff778108a2057978202881c15c0000018800000313019731139d97fbbe73d988b4bfc250e00efed3029e00ad7e5b5a0f776a1a837fe1e052ca1542da5fe12e0000019cb5a1a40f485c463708b8548057f2587c6086edcbf2c0457e966983b88372df0ff7ffd300ec4438ac373b05cd3c229ef7d034849a56e11873dac51301126af9af0cd065b406a00e0ffed3029993d2d83b8ff802b44336b83b0a750ba311c2ca190e6a4 (by decide +kernel)
theorem h14_79 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_79 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310)] 1 b14_79_0)
abbrev t14_80 : Nat := 0x1210394004f00c7102b304a14280d3022c4104b0b901c200f102e10
abbrev c14_80 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_80 hosts15
def b14_80_0 := c14_80 28 0x30a6a21e02f82e3aa43084ac800540af29212069d1a7a643ae0312010141004d59210337052119310d05830b812b410f0181011f1019022180d902d9 0xdc7e1ece368b5a7c81418dda638958d40483bc73df9ddea2c7f683d2640aff8c4eb8af22111e9df000b660244cdd3f12f9ff6000a21d560e21e117a9d7a3788b96affe9823c004217ffffe80822921de6112741bdea488a9d663801fa201e15efef8c43950f11f873cf6a6e0e44f610ae13804807a421c02d4e9e12bd2c7e42449688c0101ef3d7012c115cfa0300ec2e6ba80ca4 (by decide +kernel)
theorem h14_80 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_80 := growS level15 (certifyS [(0xca96b3724180,0xda3c602951b748)] 1 b14_80_0)
abbrev t14_81 : Nat := 0x8a20391204d00c3102e102e340c0c302341104e0b900b9027101c20
abbrev c14_81 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_81 hosts15
def b14_81_0 := c14_81 28 0x30a6b62cd9ac3068e888bf1c2cd90a8e26700f0701418137800950b340bb04314451100551abc1abd1a3d0abd12b04c924510619023180810085803f1009 0x162002b65021ceaa0832157c52674fe3dce83c4e50012afbff0e23737bc0568818927d257e3fbfe1bb7ed1fde7372c369ae3d6360d1112006aeab2ac4c802bb98880310899f4c66f05b484412980809b0807cbec38e8e5087b911fb01fd781877d11697f84a1c01dfda6053c015e0a6b7dd092873add610414e267610c0000005824b6af499e0490f90aa0dd147a5b07a7fa00a643b4cb80a4 (by decide +kernel)
theorem h14_81 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_81 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xb5c493827160,0xd45a3210bc9876)] 1 b14_81_0)
abbrev t14_82 : Nat := 0x9480394208700c7102b30231c28243003c4104b22941c280f100f10
abbrev c14_82 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_82 hosts15
def b14_82_0 := c14_82 32 0x7bb1ec91518e8119ac8be9981fd5e891517c30a5088119e28ff61291f604821f08458101080d8a53300570a361a322470c5905192118156216d40141004d682510d510751535121dc10f00b1 0x5217ffac8e4ba8d5a0c60073b8224581e1ec13e421fc2a7fd277049a1c591e08d311028b61bc018fe2ed53fc112d2646357238efcafc5717f084a5a3fb53bc43adb60ccf1f647b4584807ea2f8fa9178960d9300b1cbf9fef8031090802b0000001ace8553959c155979c43e42416c4a63bdd5ba16f5bf6372ce3cba573582d5a5726a88283cc6583125ea9ecde10c018d3da624b9ee2159cdede0391b4d215611ff805b7788b7e88c3ec45205dcb7311ffebfebc847c32cc88720ace56876058dae6aa3 (by decide +kernel)
theorem h14_82 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_82 := growS level15 (certifyS [(114,0xdcba9826543710),(16,0xdcba9876543201),(0xbad68453,0x6cab947d385210),(0xc954837120,0xd9bac316458072)] 1 b14_82_0)
abbrev t14_83 : Nat := 0x15402211004f2083102e202e043c283003c110c20b800b800f101c20
abbrev c14_83 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_83 hosts15
def b14_83_0 := c14_83 23 0x7f8b6dadd07d7f2e6da87a61a51266cc1c7222d261846c0f07c001b8e74c11d0e300494831014100f74005c1ab81af481904990211 0x1c77fc388977a7849020edbd4c108bb09788557806bf4678674fd8321c0000002687efb750c482dff80000000510000000000a344003bbc00a6cbc10d343f0b6600e829ebd52f821a01641137c8b643a08a1148114e127eaf60ad768900cf9c2fe06a0200fd6b05ff0f58fd427fe912ee022e03fd85ff8050a426f9aac0a4 (by decide +kernel)
theorem h14_83 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_83 := growS level15 (certifyS [(50,0xdcba9876542310),(0xdc98a460,0xcdb489705a3216),(0xb7a65140,0xdc7698ba103254)] 1 b14_83_0)
abbrev t14_84 : Nat := 0x15442211004f2083102e202a043c283003c110c20b802a800f101c20
abbrev c14_84 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_84 hosts15
def b14_84_0 := c14_84 67 0x614d848db6ec91b81cfbab6c0dea90f54cff8baaef50e3f05f7bda6f36dcaecf7d18bc611aae7151da4f43f8915b2c7d7f0a5ee24a507d6c8d508c6f9d2a9151aa6da86861a50012b0b0074cb00f07850183210181400540bbc01103d38cb8e7572b2321419b48290c2184318419c9214a211a210621451748110211003f40053708310c090581014110bb901104290049c1afc22102a151272840e5da8c118819 0x168c76eec6df440f3ec322e9055b4ffda9f6fc770d0f67b1490fbaa9e0c9fa9bc6ccf6ab0f9b02b21c9a753f53ef1409fdca0f23ffe1c44b9d1e047d7b8241dbe5be3f27be010ffef0f77f13ad9b1e5e732c2d59e41f87b8bfe9e688f21f6fccaf90335030d1eb800ad57fb49d4fffffb00001e003caa00009ffffc40079446e5fba95941db3efffff0000000000ee39b529a259904a75e01fa11fdfe6e03afdbcbceaf979dbb8fee85b59d806fcaaa3faf2e28631b989167920a290b2c074412be90e00000013527ffff6de05700000063bddda2222c1640000018a99d0224500ae21fde0c422208c4447b3bdde16c000001888a7f8ff778590ddd430f80c97f7e08248447be7f807083fdb3be43d5d2baf0d09272d9bc262394d05f34410023a2bf73fc238004119c3a1fa1d94ffe321dce9bfd21da0001180083e20aeff43d8600ea00995cc40c07fb5025ef845fd35010011caabfff0ec0001f04007c005e14e0fcbc4390efbff072710401076200000077ffc002d056d3a4d11c2f2b470ec1268d1a2a4 (by decide +kernel)
theorem h14_84 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_84 := growS level15 (certifyS [(0xb7a65140,0xdc7698ba103254)] 1 b14_84_0)
abbrev t14_85 : Nat := 0x5b0307008d0343143814380832242403c123842b00185034803c20
abbrev c14_85 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_85 hosts15
def b14_85_0 := c14_85 70 0x8189e486e7b085248476b9f491c1628ff5b886ec1e8fd40a8520b890290686f12e91f46c8ff44c8ff6308525c885266a8ff632092558048b0a093adc029fe42d0b0f070e17800520051059f08370c350e320218e131c01902e205377f263903e4c41894019154920110e1b800914291425046104a5118105a10d81214f011105c114c904d10c5140950c2114851455108d144d04c5013fb4013f110d01850c85105d00d5 0x224ac782510dacbfa076c63796e428cbd9ed2b4476d059940c3c9ad36fc39ad9c6e041c6e8d838080b7e91f5c90cafa4eacd508fafd040750c002f81e4fffaf8800000001ee4c0be22fadce603c80c521392be3c80ee4946dec6d3fba94f79116e29d196394e7933b58a7c75c8333f82d39677b018f01d7dab8777c7e8181cd381f2f638c7c9ad40b712c44fa415efa12200067ffc000001251010edcf00ab5ddb7bdd7e16422020ac002a000000c4002200ce3bc62885de16d4fb7777c09a22a20a54441084000019cfbff7833442d98000031087ff6666685b0abd535a9c32ec476758f88e1c000003d2aa5a8284327b00d0dc309809fe24bf5efb34117868ff86a0000fad2e96ff88e4b612ec107802f886bfbc025bdc0d4dc11d6e20e4a20cf077f4391401d403be81ff801eb641cbbe114cbf1732847000aba3ac301d832896da08ea6f4b483df289d65622801f5f09cf877e504b010454013048d68872dccd85600268027000840357ffc000728003604c72a90a3 (by decide +kernel)
theorem h14_85 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_85 := growS level15 (certifyS [(152,0xdcba8976543210),(0xc57261,0xd5ba9821c43760)] 1 b14_85_0)
abbrev t14_86 : Nat := 0x1130a49151408c310362828043c143403c12ac011820ac126083424
abbrev c14_86 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_86 hosts15
def b14_86_0 := c14_86 23 0x91f0f091f0be8be40a91bdae918a9c90e57c918a9a8563e864f490230ef403b6fc03410221445b6d5ea81a450d0f01615c32c101d10095003d8539 0x612a044ad581ab8e50a5c9de55819e67673f9c884c37557e68c794673e35c8cfd728f24d27cc54911d62f3f94d714bc01126b83da79e14995248c8b792900000004b531dcbde00a3fbc4444401440043fff8002ca88866f6f00597be199e41e15ea83ffd957c16c1f4631ae1065ffff1ae1c22849ea15bf050abc114922fc2b447800002bee81610720ddaea131242791ac8aa4 (by decide +kernel)
theorem h14_86 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_86 := growS level15 (certifyS [(0xb9a581,0xdc95b176a43280),(0xc4d370,0x34ba98065cd217),(0xa9c7b56240,0xd759a8c2b03614),(0xb7c5a483d190,0x157403b6ca82d9)] 1 b14_86_0)
abbrev t14_87 : Nat := 0x1070714008d1043102b30280832043c03c010c10b40384026802e10
abbrev c14_87 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_87 hosts15
def b14_87_0 := c14_87 62 0x8abdda915b1e8a5b2227920e55e44e62b10c210bec01c84400a48009151e1300bf401140af65893a6500883c43e3a7ed4b2f1f2d5f6f0fd2b70e7f473fbaa3580172016a013205accb9e0311019a430a48a40a81840120210821024130d3100912851273801118052a0509190481088920eb40412045500564eefc0cfb145b20110845042182099005 0x3a0e14ef5233f9567deb0d93cfc363648f37383ffd50270bd43f9fffdff7001fff03d99bb31aa7f5da67f615995e222f028aa6a1ddd10298aab35579e1556ee9088108575232adddae0b2a6301599882b8000001988a0ec6f800591631feadcd0b22000000000166800003f77e16d2aaa68ebe9cbad873d5a1fc08106084123bab043b8caf7450fe6adb9ae20d3c631a0f4d8361b420a65e21ba218000000390eee020dc1b5c39c6249b973fac413fda558882d742bc8445c0042316e1e243b832882bffc81b4083aa1ff587601fde00e7431474379edfea03b0e25586200480576dc06001fb3fe9c039003c2ffe800eca91787208a1a7fd803d0e28ba7b04bc3c3fc1ab0010801d801100b009cce027d07a997e7b0760c7c7da4239166eea1dc0112e990b61ef852ea44114b774c203f00002600fe0ae5a358a4 (by decide +kernel)
theorem h14_87 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_87 := grow level15 b14_87_0
abbrev t14_88 : Nat := 0x1590714018d104b102b38220832242403c030802e00184207842e00
abbrev c14_88 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_88 hosts15
def b14_88_0 := c14_88 32 0xff0b6521280409016f40af8025e08b618bbe431613840106170c530473472b01fb24052015100d0111018104814401024140e70281102502090337401108250019 0x579ba4f8432a9681c09870000000059887fd0000005b7fcf800043000000625521ee87bf0b60f458e0b1872fbba3312c88e76da9cf712403c02711ece16b1dbe64396425c2bf392294211ffffc71d847696731d88319c50a4387fc2ffa9d7e2222b917a8317f7dac1a9f406b0d40001fe6a0e9fc37619bee0029004409c193fb61c80002180004310400a604c30a8ea4 (by decide +kernel)
theorem h14_88 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_88 := growS level15 (certifyS [(48,0xdcba9876540213)] 1 b14_88_0)
abbrev t14_89 : Nat := 0x1350391009d0043102e300a1822043c22c038420b402a4007903c00
abbrev c14_89 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_89 hosts15
def b14_89_0 := c14_89 21 0xf0740bbe10b204104c71a43014140ef50eb065304d300f3404108110049020942010421063710050131 0x597c1fa687e16c441ffe87c00ba9f7df57ee725d2bffa001ef69c5fa5114b083f807a0dc36c91126527a1485c4796088fc000001bf97ffe06e00065c4295e1cb0083fecc7554c45d5741299680061d8e8fd00008e000047001084070ae28ca4 (by decide +kernel)
theorem h14_89 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_89 := growS level15 (certifyS [(0xdb8753,0xbcda9786345210)] 1 b14_89_0)
abbrev t14_90 : Nat := 0x3310391009d0043300e300e1822043c20c038420b400b4007903c00
abbrev c14_90 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_90 hosts15
def b14_90_0 := c14_90 14 0xe10b164314c32041404106470141025700d7004990b3028180050c11 0x53f7be9ac18cba00000000126000cb3eb415a1552ed308e0001d661682be000000de8003b7e82c1b845000c234af3e003b1b323fff11c0ae72290a4 (by decide +kernel)
theorem h14_90 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_90 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xa5d170,0x1cb59806a432d7)] 1 b14_90_0)
abbrev t14_91 : Nat := 0x11c0346008d0047103930210832143803c422c02a423c2014880f00
abbrev c14_91 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_91 hosts15
def b14_91_0 := c14_91 65 0x871ebe76b58c60b380915b08915afc84f1e48fc1be91bbe076e8ce86f08c86ec1e81b8a4857e14026adc448132700c09212d0b0f132011020950e380419060b02ee54c9033c0fb07bccbfe437e63fe2334fb14ff56774981f26354b6ecd0870281297698c0c741c108c1218505c120251489630510993e1b110188b1103943410161c111813121458191048504a988a9059181a98039 0x533103344032cc54fafe83448e7b638b67d066d9c96a8b1b68503dce6fadaad24dc4f7d8d00d5d69cf931a04943bf2567204a75a0f05f11b83f8e784774170ef3772807e07b3e322c5e0166f619fc83cbe2bf49af40240fb0885976f4b0671216fad7febcc31abe99867888bf0ae26fc4490382bcaa1c1fbc2154cde288898057988eb377442a843fc15c005041984400019b383aaf43782dfeaef05e8821dddd5e166f780088a8857210ffeeeaf0b31d528935ac65d308f4208831601de876b11b680e43b9660377d9cc3a4434f062c43bd49bbb41ed85741781156e2c9b288aa2775bc086581500607fe7604a9995308760015864fba4a22d1a040ac410ddfb601e859ee5c1ddf3cf2584197e79a41ef0f0ba8c11465ef19388a596176a1076a05aa8208d6670de88f3d2f2618451b6750dd11f86e3586a4001d7dfed201e86b0c700f64fa6fcf08a87785807737fbc00767010be210400005fac248fdc63d0f61a858e2aa4 (by decide +kernel)
theorem h14_91 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_91 := growS level15 (certifyS [(0xc6958432a170,0xd6b1540c9823a7)] 1 b14_91_0)
abbrev t14_92 : Nat := 0x4b0a58110500c31027083a043c342403c0118131800ac027002e10
abbrev c14_92 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_92 hosts15
def b14_92_0 := c14_92 37 0xcf1fff07ef0fd413fe832f2f473f44970291bb232011392bb0a398439053044118631009a0c302c10181088100db4021404110050045802104a1509b80090111081101af02a1016f0261 0x1371a672a68cdf5b90339d7cb5506970d47da2ed37e27c68fd8f83699895fcf6d97f34b0d7f10e5ae445310f7006877047c0130e73f48022b4e86bc221ef0fbf00f6bd75c8f08bfe636643da81642b8001b2b2b34e1ed5ab2159f14ae57025b67670b40017d3c92443b20d36f0dd9c038003fb65341687d41c03954fe8583bfdfe201ac008210ee1de0720000fe67d273711502bc0ac9703cdd447c0135ac74e0df00008e280af64ca4 (by decide +kernel)
theorem h14_92 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_92 := grow level15 b14_92_0
abbrev t14_93 : Nat := 0x13c0346008d0047103930810932143822c022c02a423c0014880f00
abbrev c14_93 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_93 hosts15
def b14_93_0 := c14_93 42 0xdb37ff2391f068cb3f614e8663282430ccee01d84800f770c380c12ee54ca90bfb07f2a7a1df34b308410161114111112c0b250b84011009051b045b0029040501c130db4011440160e3201120214009200550b754a702418141 0xc95e5aa0928801644180b87684f973e9b3da8966e86bf46c010419baaea9dc5be5d2c81adaa849956c7bd1b03177e5ccef0559353eef08815c2229fffde016c247ff1119816c000001888c03c000002d87ffffc03cc2da776a24b229976d872b187ae5442384456ef4884704be9ffc401ebbe3e431070709ed387f103fdd669e41ebff40290005f0cf8270dc77841ee01f04ec001d80033fffffffc23c9d1dd3e114003c018c0e6170d448e8770ee22220ad1023106bafe2101bb50eff0d5d07a0b87a25420a7fb6ed5f08be4415c41f82ca17a50a5 (by decide +kernel)
theorem h14_93 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_93 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_93_0)
abbrev t14_94 : Nat := 0x9520306208d0053103930290832242c03c026840b42185034880f00
abbrev c14_94 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_94 hosts15
def b14_94_0 := c14_94 30 0x91f2c091a126614b508e06842d0b254b1e13840140e72086600c7620d2078111c223823308218421804180299293880df0c70281067102b72085b804a501a102290079 0x3d120cb9977e389fd07050f0ce31f7c379e4f3f2de3a48c83c07fd11d09d4556dc165fc88010fef000edcf0ae000000c5de777222105708a000000005b1100402ef3c2ea78c7d447879773c40390ef6d3f60220929fffa1da000d8002e21e3de0e605a01494887770f6b4a8a90ee1385b1688b96c4034c0960957fc681243afe67020d200d8142c15ffb504e804b056ad02d50e60589a2aea4 (by decide +kernel)
theorem h14_94 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_94 := growS level15 (certifyS [(0xc57261,0xd5ba9821c43760),(0xa7b650,0xdc6798ab043215)] 2 b14_94_0)
abbrev t14_95 : Nat := 0x10cc2311009d004f102e102e2822243003c118422f002f0007901c20
abbrev c14_95 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_95 hosts15
def b14_95_0 := c14_95 15 0x911e7a91b82e91b84091a0282b49dc014105c1433340bb043154110209025700490085 0x20bdb0b2f7c85d842049b9603bd9d4b2f4a0d9d93c73c22db6c2d0a0572f9fa50a29ae62172000000164c0000002089122733b82982200004622174c19f5bda3465fb868e6d82287c8e33841dff3000dfc5dbb26424af50f00d6418ae82ca4 (by decide +kernel)
theorem h14_95 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_95 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xdac170,0xa1bd98065432c7),(0xcab5649382d1,0x1a5c3274b698d0)] 1 b14_95_0)
abbrev t14_96 : Nat := 0x994030720090343143834282022043c03c122430b42304014981c30
abbrev c14_96 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_96 hosts15
def b14_96_0 := c14_96 17 0x849d9c26530111890f524310e3804108419a110a1f08296263180510450465016d0319 0x1bc4862a0ba9a370dff866a99299057288855660005b49e1e7e6def97f4de0161c8002f05386498456d2f6604432d2767f083605c0a6d90291e8470591a8c0827307fb03d7e7e79918931d94033d12798a6c93c8a61d88419f (by decide +kernel)
theorem h14_96 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_96 := growS level15 (certifyS [(0xc57261,0xd5ba9821c43760),(0xb75310,0xdc7a98b6345201),(0xa9c6845130,0xd6b9a47c180253)] 2 b14_96_0)
abbrev t14_97 : Nat := 0x1580306008d0053103930210832242403c026842a02185014880f00
abbrev c14_97 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_97 hosts15
def b14_97_0 := c14_97 48 0x91c0a88fc1fa918f4c8e269491c16891f2c06c34c824a90822a0860c71a001c890010f4601d836254b21397040e74167018121383e61650420d3a0903330902da8d3a76f63e0dfacdb53e320159cb31049102911051805100d0ca108a908d108c5068102c1028905910151202904f904850139 0x58023483589e2530fa37bf737f862fba03fed9e982a83f875eb41d14c226e169daf3881e0bd546f6213d38f28d2cd8faadca0277d0fe0dddef0a2f311320f09777b88000827842dc88880299193d7000051919986def053553b79dfe215d143fc404428fe60001100059ffddffe00015cc20000cc51436778002c86eeff9210059111006df0053e201fd551615c80400000002cc776137c0f49757dc1d2310e0579ba03fac61eba083ba403524239e200bb908f4d46352c4534e40b10fc38008007bb7736cc3d0fecf00dc0ffc14dd4cfffd1169ca38c37159a3a41ea6f73b10f6f7c62b28471001ef072efe4354107cd20bc288a007fb1d609f08f8cc0b9a1f864d9ff908e72ab320e60ca58e28a4 (by decide +kernel)
theorem h14_97 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_97 := growS level15 (certifyS [(0xa2b1c0,0xd0129876543abc),(0xca86d5947320,0x5abc4638d97012)] 1 b14_97_0)
abbrev t14_98 : Nat := 0x5030714008d30c0102b30280c32043c03c010c10b40184222842a10
abbrev c14_98 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_98 hosts15
def b14_98_0 := c14_98 56 0x7f57c091e4c6917eae88f07c9018128f89f091f05a9023a613a0ac3c4366bce4ed4baf53cb37cf17e70f6f0fd2b765cf2249accb01c111110481202104219001080900451cb71281144f11410019510103410881a0e34041401100fb00bf00f78005708b118160ab800998532011124102c11a210825523f1321 0x6fa8dd080f7e999cc768138c71004fc67fd9bddfec80714971fc7ffb808f70798d64d79dcacb44bed20c43ebbc040fc3c38f45cce21619c309e8126871d4026b257abe914c77aa6302dccfffe55520aedfad73197b92feb792a187f79fdc201fdc3d95a1d9991f880f78008001cdfd3baa8415cd45910fd4987507a249e70fdc44100000001ec0640c66116a3a0b0420c01f3b01db43609c3967495643b8ff8a00dc0201f2e1fad80ff0000000eccf694803f80082300ba803b60731f8b254045feff84a68938c6786077ee051f03dee00010df9f07e06bfc0086f602106a0000fabefc4b87f00508708d3ba0ec0001fd1c2eed222c011001005333bb3b0e7e67068888b0971461bd7f080187f8d558b0e6158ae42ca4 (by decide +kernel)
theorem h14_98 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_98 := grow level15 b14_98_0
abbrev t14_99 : Nat := 0x11842e10108d1043102b202b2832043c03c010c10b40284207840f10
abbrev c14_99 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_99 hosts15
def b14_99_0 := c14_99 29 0xef0f8e276c6f1f91c22e5da324a0cb1e1302410045b08bb04b1141280d0529439f209bd8840108210481985330d320eb00198011100900f701c112b38321 0x3273c2a5eadcb4712066649a402afcba389ef406c945a9aeea812f445a86a899e1e7b0e406763fcd6a03b02010031ccf0a608898035ba9dd444320b2a47280d4bad2ff110cd01da006015e7340c0041bf8fc2a222893ffc40414a000001edb5ded8d08fd2c2fd0e78009601cae5eaa0391e27d8627f7d588b8961d46d7a1fbbe1440d7a0e8606b7b03c835a0d21020ffc2e81bc0478a552ca0fe19aae42ca4 (by decide +kernel)
theorem h14_99 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_99 := growS level15 (certifyS [(0xc854a3b190,0xd8130c7645a2b9)] 1 b14_99_0)
abbrev t14_100 : Nat := 0x11142680008d1043102b202b1832043c03c020c10b40284207840f10
abbrev c14_100 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_100 hosts15
def b14_100_0 := c14_100 67 0x915baa4f7f21a1682cf99871524cbf0f915b1e76541227920eef0f868a0e71526a8123aa8dbf3866e50c10dc62003dfc49413c431e13024140b74281001920210045b9cbed4b9b3740cf409f4c090561616f05290a8130d3500112732f534a0148294881048108a18041801100fb00bf00f71005e08b0181a0ab1009282124210c29545320114c2148250969c23f013181d2ac220d 0x1e5d9cba3f7471b69fc534502bab6d1349edb4d21b5bacab01440e4487999e7175e91f419675de29f9fd7a20fa38826194320e607ffc53c03c3f2c00c3eba060057f9ffc01d43ce0aef0f595648fbd7def23b215125cf6c66c64780cd8f1b3fd1017299e9fc3467973fcab807e3d9e8f2434c635073c18f77d087fff7be015c000108007fff6ee859ffffbfddc015c4448148222600d54c5de9a1105728000033108802b1111f9dddf0b3089082d5222848dfc897f0008910ef241ef1e208a47da95c496e2859073ffd3fe03da4665ce1ead8d90e87ea6cd7b83dba80a51f11d9fd1cfc3f0023c83fbc01f95cbdfc41140000001c800809f821ffffffffc4901c74f74387bedb9f803dee00010df9f67e06bfc00fdee0220d400008cdb726dc3f80284245b4ee43d00307ec4b974088accf0138777626da0e74d40e50ee0088000010f88eef5fa01b97de70207e00807fc3d00000001ee0000019fd55887608e166f8daaa3 (by decide +kernel)
theorem h14_100 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_100 := grow level15 b14_100_0
abbrev t14_101 : Nat := 0x58c0306008d2043103930312832043c03c003c02a42384014880f00
abbrev c14_101 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_101 hosts15
def b14_101_0 := c14_101 20 0xff23716fbe20d32250e38021a0cb2d0ba10ff0a370a7100504c502c160cb002960c71009444501510161 0x754027bb804c4ca82f6a5c98e76053d85977f5dd77785b05113062225ddd3dde1654412021ce00ba9e49b435b7e5d8c45127222c4dc429110cb29b0921222e6b11276ed0c8988be212eaca2385003e1ddebe1b80adc85e7640000023f7d0385e20921380ac385a6a5 (by decide +kernel)
theorem h14_101 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_101 := growS level15 (certifyS [(84,0xdcba9876453210),(0xa2b1c0,0xd0129876543abc),(0xba9876d321,0x3cab896754d120)] 1 b14_101_0)
abbrev t14_102 : Nat := 0x9120306208d0043103930290832043c03c022c00b42184034880f00
abbrev c14_102 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_102 hosts15
def b14_102_0 := c14_102 19 0x2d0b01110805c2238041c287100980b3028112330821107304214227012140a7007710050029 0x29e33c421f025d0e717007394d182110566aaf9c209963ea41df7ab4d77e25b9a0e8f87f008dccd10762f5c98c474001b3dbe85300037bbaf3061f800075e234272c1ffe01e8000d9000760589a2aea4 (by decide +kernel)
theorem h14_102 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_102 := growS level15 (certifyS [(0xa2b1c0,0xd0129876543abc)] 1 b14_102_0)
abbrev t14_103 : Nat := 0x182a2250210500c31027083a043c142c23c0118121c10ac027000e18
abbrev c14_103 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_103 hosts15
def b14_103_0 := c14_103 22 0x7175c206198707de177093062902610a29703320ab01a100bb002504c160cb01c51009609b0291019101310929 0x658030cbef9b091dee6221daeab00ba9ded84d96fe5d1d8ae464093fac5513106f1ef10908b1de1d00e7b426ef488a84bc8d8d097840b857efc013e000756120130efff5ffe87bc1150c0760415ef0e5f5108d00200ac04004b5e405cb8452faa4c61e86352ad64a5 (by decide +kernel)
theorem h14_103 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_103 := growS level15 (certifyS [(0xba87d621,0x6cab978d543120),(0xd786c453b2a190,0x742106d83c5ba9)] 1 b14_103_0)
abbrev t14_104 : Nat := 0x18222258210500c31027083a043c142423c0118111810ac027000e18
abbrev c14_104 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_104 hosts15
def b14_104_0 := c14_104 26 0x6500fb896387070805de17646d101a81412102a1122138d398b348213025ab030621609b10090261110131630181207b01110809 0x88ab77777851354ff7acde0b3877780077185d400000629ded7ad96fe5dee483576228f23f1400492a690190828877f867f4ad0a7847740808bbf388c03d18ee8062db901c358ca920de22cd9b6404849248d77ee11c004eb72cf9508b87c8461bd9badb439800c02bf57234072201e0561aacc61b86352ad64a5 (by decide +kernel)
theorem h14_104 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_104 := growS level15 (certifyS [(67,0xdcba9876534210),(0xba87d621,0x6cab978d543120)] 1 b14_104_0)
abbrev t14_105 : Nat := 0xab0259010701c310260c38241414242340118231040ac82e103c00
abbrev c14_105 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_105 hosts15
def b14_105_0 := c14_105 22 0xf4dbf69b91ea7483f8bc0439a403d3500421b843b063044129470e0f01810d0f0911024102e7120501e70131104d0849 0xda6f4e90cf14e8c792dc29bb41f3dd2fc42f6bc7ef0457f7a95f6e8046666614c0000018eaae0000000af33c1ccd43e05dd35bc01be872eefb0ec7188fc0d4cf0e4be48059824d0de5421114f43599e20b7fa84f9f837c12239905924a08e0027c45f1435800a98006f61dfe8f71b808e08eb246ca3 (by decide +kernel)
theorem h14_105 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_105 := growS level15 (certifyS [(0xb4c270,0xd24a98065b3c17),(0xd8b796a140,0x8c716db95032a4)] 1 b14_105_0)
abbrev t14_106 : Nat := 0x451030d0107218210321c30043c202c03c1238010c218c00e083820
abbrev c14_106 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_106 hosts15
def b14_106_0 := c14_106 90 0x7f19508ee4e691e4fe7fbe688c5aaa8c4fb288f2a487b56490282c87c05c825d50227d0c22757401c98805adfc16818c330a36c015810937b4070f44050394fc7143124170c330e310f3402120110e8134e3cbfb83ef0b51df84ff1b5f480579a31a81200d120909814015484138630121043804383390015c11080912211b37201532050362441d0724050378e80a412225640102314451019a740c1f800514090641161114415e015a1160fb80410aa1088544910339c404c10c81102900ad242902e502690111129502d5 0x95793b10ad87f70eff31fd02db1020003f8c4e8b4b54426cde630faec78956c947d25ba238631e93fd1ff65ff8dffb0844987f36a9cf5b9b266e8d020533c5a788f42f87d4fe2cc4b40878307ba24ae029ed4f15158360fffc0000a20000000012599608800014d665c9aaad0abd5f990aa98550cfcbbeaee0b28981828904d40010440002acccabf40000ae8888039a20164000000cc37bbac020d100fcccfc0ae113000661a1fbdda20164544414a888829eaeef0622a2220c7ff9d5dde12c3558089d0c25f46803c03b1724637843a987b3208206fede0106c3cc3f03fa56d15a211d938642888a9b8025f88618602641fe2cffa4a114aaa31a43f0cb0d1a1eb77d7a8394bfdb300fe00a10fb7084fb7bb981b80003fbc100043d45e6b3cc22934cb6d421a2a1834841800000073fbfc4035a100f00df884a818c0115cc60521081f8076338f781b8c9701b1116001aa60ed4cf18dd10cbbffc403f4a00e801f00448002700ec51fb2a1c9a11015965b17781142f8b11510f69b86544470000000dc9e4659c3f0e9ae561ecfffe021d80551e450491d5daa0739cefac0e6efb1d81cbf40500d70e620007a0806c001f8009fc4008701157dfa001cfa5009406e934b0a4 (by decide +kernel)
theorem h14_106 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_106 := grow level15 b14_106_0
abbrev t14_107 : Nat := 0x11092604004710c310332036043c0c3803c003c020c219800f082e00
abbrev c14_107 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_107 hosts15
def b14_107_0 := c14_107 42 0x71753a9017e404e25eb0c340cf430f04093c23bf13ef0b8f1f742312211415180502e1027130d7a0e30029c0012011500140db01c14011200512c11009200910bf909f484104410849084512510161114111258005411f 0xfcb8702ffde49833dbcd345898682e24e6146643b3337816e64680b3220575550ffde000b2400000668910ee664685d4eb08a1411b2e9b2783c441f37f2e01ecb161f8d449006009c204b24b047fffe000ddeb58712824bb93c60c41c842ac1711eedbf85a61021386eb1486e1cfe0a40001fbc8c23000ad6c960b5ff2014fff880313e057a0dca82b8a240101fd9e90977a7093788a41bc217fef11f70f67cc84bffc4017cf9190b60dce148d4e286208ffa00200023cf0d3906e184cafc8a3 (by decide +kernel)
theorem h14_107 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_107 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_107_0)
abbrev t14_108 : Nat := 0xe40215010d00c3102a083224182418230111c00ac0380207041c20
abbrev c14_108 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_108 hosts15
def b14_108_0 := c14_108 8 0x7083608b01c9a0806f100d0489044901a5 0x2a00000004596da222080534444d9bbc002e9826122da7ccbfcf22b6a423d6ffc4807ff3e2478a23c0e64b302a5 (by decide +kernel)
theorem h14_108 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_108 := growS level15 (certifyS [(118,0xdcba9867543210),(0xcb9843,0xdbca8976534210),(0xb5d392,0x3c5a2876b4d910),(0xda5120,0xacbd9876143052),(0xb9c85210,0xd89abc76243501)] 3 b14_108_0)
abbrev t14_109 : Nat := 0x1450254010d00c3102b2832043c342803c011810ac0388207042e10
abbrev c14_109 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_109 hosts15
def b14_109_0 := c14_109 23 0x6db6f45f37871e1c7f17473fd083b083c08b02818181e04ba06b874940c20f04892481100520210019418120eb100901a1 0x849493394510d30797ffffffff80004050242c0e4dce3204e92854cba7418013ba8b5835bed692422eff109437880787bdbc425c04202baacb72c0821ce11e1bfe3588a1115cdf027e545eb03bc1bc10b311d19a3f01412c32010807a801a02d55f1f760fc43680107a0600fc00b015a276da098a5 (by decide +kernel)
theorem h14_109 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_109 := growS level15 (certifyS [(0xca974120,0xdabc7896513042),(0x86d5a4b392c170,0x51342608dab9c7)] 1 b14_109_0)
abbrev t14_110 : Nat := 0x5a0254014d00c3102b0832043c3c2003c031812a80188227040e10
abbrev c14_110 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_110 hosts15
def b14_110_0 := c14_110 18 0x7f6b6f52e8ff4b0c681491447c91f29c30949291e34001c85c061d8c40af02a104890989148502d5029901dd 0x1ac02f5f81d9ac359fc423d27819b43f4ebc6b1ebaac7df3ecf7ffffffffc00000e6329fb3bb40710818852083081c508fdff1fd3e1a0b9d60a602770b4744a56a2ca17d8315566aef3c2aa99dcd23310ae5000006769569d5a9eb2fc1dc897284915542780437e538a1e0930047ea34a3d647950c8419e (by decide +kernel)
theorem h14_110 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_110 := growS level15 (certifyS [(0xa8b76450,0xdc789ab4063215),(0x76b4c3d2,0x234a98675bcd10),(0xca974120,0xdabc7896513042),(0xd8b653a2c0,0x80629d7b345a1c)] 2 b14_110_0)
abbrev t14_111 : Nat := 0x158000f030500c3083a2822043c242403c12281328018c017001c30
abbrev c14_111 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_111 hosts15
def b14_111_0 := c14_111 44 0x85486691b07c718798053c7001a1d00a2100fb903e944f030f07400522394c902e10dd17eb0fa3af1241128102c19221b0931ea6bc100954c31ea434546308614891322502310245422120db1b0cfc8041058182a1110140310111107b104521bf02a5 0x287d2e8f11bbd6a07d943a79de46addcd0c2a238554448298b1000000051ddcc1dde010b332f3b3330f0b7ff7777c08621ff80999785d888b02b00000033110dceeea0a3fffffb33442b855890ad1219743fffa1e20b799e76821d04d0bf188e40a9c29a23a58891007e77de7801fd67fea1a11437c4279486c843be9baffe1edc2e6d06ed5cd056800047c7889ea1fc7b96f02c49107d2003b7651c26e22ff6fb490f760b6a4388a477dc2d05f2080de552aa80ec86b69203fef323dd822eb0bf2a1dec2b0290ac1c30dd981685a26bc0b9e238e1fde20f62ac164e8a4 (by decide +kernel)
theorem h14_111 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_111 := growS level15 (certifyS [(0xba978621,0xdcab7698543120)] 1 b14_111_0)
abbrev t14_112 : Nat := 0x1510158030500c3083a3822043c342403c13280128108c207042c28
abbrev c14_112 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_112 hosts15
def b14_112_0 := c14_112 12 0x20250f079101b03390a380ab402100eb018100a5009d1019 0x27620ccbbb00b6d3c5e00acd72f8773fe4393d5a8a8f04b21ede16cb36fd83950c90283b0000ec000d887341d841fdd929ea11e29b74ca4a4 (by decide +kernel)
theorem h14_112 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_112 := growS level15 (certifyS [(0xba978621,0xdcab7698543120),(0x9876c4d3,0x34ba89675cd210),(0xdb96a342c1,0xb1d3687952a4c0)] 1 b14_112_0)
abbrev t14_113 : Nat := 0x958004b220500c3083a2022043c342403c12281328008c217041c30
abbrev c14_113 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_113 hosts15
def b14_113_0 := c14_113 21 0x918f38cb9feb8f0f07d093c8d3025170a3344330c31101505314b3201110450481011100190409018100c5 0x6269dbb0e1dfffcd40972445e78419a48341c25a5e8d6ea35e7dc1e6687dde8705930296f6bc4c97f002d00cf3907a0f8473d71f190fda000001ce18c0686e184fa41be97d08807f000084c7e9ba0ecdcf9320712c22987f7047eda7052cfffa60e5960a001c9a23f381d8616b042ca5 (by decide +kernel)
theorem h14_113 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_113 := growS level15 (certifyS [(0xb3c270,0xd23a980654bc17),(0xcb96a432d1,0x1bc468795a23d0)] 1 b14_113_0)
abbrev t14_114 : Nat := 0x6d011b034501c3083a1c20043c2c10238012c03280288216043c00
abbrev c14_114 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_114 hosts15
def b14_114_0 := c14_114 19 0x81afb8fe53fe4b0d17df13024102810211400d014130db047b056b402500770221006f40450019 0x1510516e890bd6ff083fff10bf400012c07b66434f6f404938cb83699c75031da97e9640613612ff7c00000478ec7eb83bdd249c1ae00211bd46b6821144aeed6a8471cc0000011c9417b083ffbe012ee07020d7e3f827f5b78a42228000390908e0c90ae46a3 (by decide +kernel)
theorem h14_114 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_114 := growS level15 (certifyS [(0xa9b7658430,0xdc79a4b5680213),(0xdcba97865421,0xcdab7698453120)] 1 b14_114_0)
abbrev t14_115 : Nat := 0x9520255200900c7102a20240438342803c130800ac4150826001c20
abbrev c14_115 := certify 9 P 0xf81f03e07c0f81f0167 14 t14_115 hosts15
def b14_115_0 := c14_115 10 0x8a17d0a3254381010121011f0031244f80492005 0x1510c3ff33342ec7dd9aff6979745a400fc10f98cf686be9c013f7876ca088f96a2481bc30fe42004900004208f166c4a3 (by decide +kernel)
theorem h14_115 : Good 17 9 P 0xf81f03e07c0f81f0167 14 t14_115 := growS level15 (certifyS [(0xca9741,0xdabc7896513240),(0xc58472,0xd5ba9426c83710),(0xb85320,0xdc8a9b76345012)] 3 b14_115_0)
def hosts14 : List Nat := [t14_0,t14_1,t14_2,t14_3,t14_4,t14_5,t14_6,t14_7,t14_8,t14_9,t14_10,t14_11,t14_12,t14_13,t14_14,t14_15,t14_16,t14_17,t14_18,t14_19,t14_20,t14_21,t14_22,t14_23,t14_24,t14_25,t14_26,t14_27,t14_28,t14_29,t14_30,t14_31,t14_32,t14_33,t14_34,t14_35,t14_36,t14_37,t14_38,t14_39,t14_40,t14_41,t14_42,t14_43,t14_44,t14_45,t14_46,t14_47,t14_48,t14_49,t14_50,t14_51,t14_52,t14_53,t14_54,t14_55,t14_56,t14_57,t14_58,t14_59,t14_60,t14_61,t14_62,t14_63,t14_64,t14_65,t14_66,t14_67,t14_68,t14_69,t14_70,t14_71,t14_72,t14_73,t14_74,t14_75,t14_76,t14_77,t14_78,t14_79,t14_80,t14_81,t14_82,t14_83,t14_84,t14_85,t14_86,t14_87,t14_88,t14_89,t14_90,t14_91,t14_92,t14_93,t14_94,t14_95,t14_96,t14_97,t14_98,t14_99,t14_100,t14_101,t14_102,t14_103,t14_104,t14_105,t14_106,t14_107,t14_108,t14_109,t14_110,t14_111,t14_112,t14_113,t14_114,t14_115]
theorem level14 : ∀ h∈hosts14, Good 17 9 P 0xf81f03e07c0f81f0167 14 h := by
  intro h hh
  simp only [hosts14,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

abbrev t13_0 : Nat := 0x145004f00c3003f103a043c1c3003c003c00b801a800f001e00
abbrev c13_0 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_0 hosts14
def b13_0_0 := c13_0 45 0x587e8963943587f61639795c75258069118053d80692601a09e00eee4747806b80c78184c2e02b9e2013f085200fd125544c48040a8524202a09786188c114c24016869c0db40128b16859a261890a62075907b228221a4a90910914b251241ef80ff 0x800000000000001d613440abc43ffcb3c8df809feef10f89d7ff7807fff78886f21a0420bbc440073fffe0000780001be0001ffff880001cffff80001e00006f9c83a9d0f469ccbafc000001d886880000051110000000921110000000a622b5dddde144a9fb33bbc14d3ddfab9998574000001abfec0000025df100f00009fff720440002bc9f800002186f410000051088ac4466685baaa7f7757785b1110006315f7787040a5dbe66599dc4bd696bd83b7b38423dc1301be10e040d6fff0f687bf54438bc455251ec332a72816dc064dc39c013806887f1f8188f500a820760b47ae3623ef43b8c39036d2f3011f946f981c8b550c8419f (by decide +kernel)
theorem h13_0 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_0 := growS level14 (certifyS [(84,0xcba9876453210),(0xca8721,0xabc9786543120)] 1 b13_0_0)
abbrev t13_1 : Nat := 0x147004f01c3003f1438043c1c3003c003c00b801a801e001e00
abbrev c13_1 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_1 hosts14
def b13_1_0 := c13_1 32 0x5c192d71d645c1a6d71d49601a517891d5dc8e8b80c781920108431004108854b541c3c4068955401b42bda2881fb0b763154882944510ea13040f78261027e01bbc00ff 0x8ae22216afe32239bff47f800003c0de4340bb0c43ebee3be3308944ef04c88ef720da7810da732e60000006643c20000014422200000014eeef8000000570b38000022cd32000008e88799a00014419c1643e0016c42ffccd000aa000000354a2639e68da97def0e09688bb8000003d0f500f0011c2954b5cc24b4f78298e3de3c1eaecf4103968f00520021c17f95d2e221155ffef00ee2d2ee0cfa58e418cb8e0973c69492c8b550c8419f (by decide +kernel)
theorem h13_1 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_1 := growS level14 (certifyS [(84,0xcba9876453210),(16,0xcba9876543201),(0xc8b7a6325140,0x8769cba102354)] 1 b13_1_0)
abbrev t13_2 : Nat := 0x145004700c3003f103a043c1c3803c003c003c01a800f001e00
abbrev c13_2 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_2 hosts14
def b13_2_0 := c13_2 19 0x7803bb92a9e01ae031e06201440e8211bb9533067b0cfa196402413090f34022458787181e1 0xfc000001d886880000051110000000921110000000a6088ac4466685d2a8000000053000000000005b2fffeeeaef0b317b77a2ca3a5d00107c5bc3bc1c8600880888f0fe100c4ee6110ccc057601c8f77fa86e0b05baef497bbb99983d950c8419e (by decide +kernel)
theorem h13_2 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_2 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(0xca8721,0xabc9786543120),(0x96a2c1b0,0x1026879543acb)] 2 b13_2_0)
abbrev t13_3 : Nat := 0x14c004f00c3003f1033043c1c3003c003c01a801a800f000f00
abbrev c13_3 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_3 hosts14
def b13_3_0 := c13_3 32 0xbf238affc143e318300d283e75c0f9d76c0348bc01ddc8e8f00d7018f03027b5009f883d2402054292101891fa210ef211824016863a005228229560f78271149a887430e80ff 0x400000000000000ea0000000000000075000000000000001dc00000000000000ea000000000000007507f703c03cc378e39a85a8e0f438eebbfc000001d886880000051110000000921110000000a77785fc00002bfffc0000218000000d443350800002cc9f800002186f410000051124377de000b20000000000166a84421557816e2f6bbd8bd3cba5e5a7183d00107c349151f62490fc418488fdcf4a39045746987c3b78187e8733bc3c01b8e5bd30d73c6f9b1c8b550c8419f (by decide +kernel)
theorem h13_3 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_3 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(0xca873120,0xabc9786541032)] 1 b13_3_0)
abbrev t13_4 : Nat := 0x14d004f00c3003f1032043c1c3003c003c01a801a800f001e00
abbrev c13_4 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_4 hosts14
def b13_4_0 := c13_4 69 0x15390155f565596075617918069a58e4a180694601a4961fa25f91c57ecfc5bb3e9606373faaa4fe8197803bb91d3501bc035c063c0d0cc420985c0595de08131004900a101027dd386188c15c8b243600aa7b041432d004e00548a3054642ca8550892130463881fb0be616ee0989437106a440443c81ef0bce16be1888c55602a615442e8251288a04fc118806a410514526900d 0x1000000000000003a8914bee710f7778ee0ceb064cbf21f23b99d83fc2dfa00607983d55b95e7fe28e2ae0ab81a8600763bffff00003c3c00df25200cf920ee0f3bc5f012036801789d407f803c0008778ea723edaec43db0e3bcf83977000016f9d5d736c679644266f302f1fea12faf23ada95a23db8533f2eff0000007784000001f87f800000051110000000921110000000a622b1dddde144000000cc53fabbbbc28bbbc3422220af34c800002388000000000591110000000a211157eeeef0b7554ff888cd0b6222000c62e0e980b8bcba02dfff00125aa690b908aa5d29743d0e0a80083ffffc00351b22100111efc4354370ef006072001e001bf8530b451178778818ecf54e039c51e82073ad7c13bf400296588416861af03100002300207cbf0402fdbb2d320ff5af8277e80053c8344400458c5bc3c1eacf3e00d403f6418bf1802900000062fdeee0c569b0818c009e58f04ff2e1585045f9a20b0df7dd188b48a950c8419f (by decide +kernel)
theorem h13_4 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_4 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310)] 1 b13_4_0)
abbrev t13_5 : Nat := 0x111004f00c3003f102e043c0c3003c012c00b800b800f001e00
abbrev c13_5 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_5 hosts14
def b13_5_0 := c13_5 33 0x1579d07ce17601a487c94f1f16307c9375f9de1805a74b031e0710055448c19181b438d146c005036e43cc0c0d073028340ec41c9101106b06ac0d78899813e20741088a4d 0x400000000000000ea400000000000000f62efe1ef000010e3b9049303644882bcee4f6e979b76ef219e7fff8001e001e67dffe1fff87ff89bf1b07473a06d3997788000000005300000000000b3249ae82511f2fc05ecf01225d4c57b86f7015a1a0451ff8df9883c9041c4423dbfc2881df746385ed12040c52f9ac0cdfea10c7340243900307e04e32c000d5b0601507bd681d0000009911c9cefd40ec00f08c0001086306f8f88e08c52a6ea3 (by decide +kernel)
theorem h13_5 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_5 := growS level14 (certifyS [(50,0xcba9876542310),(0xb7a65140,0xc7698ba103254)] 1 b13_5_0)
abbrev t13_6 : Nat := 0x115004f00c3003f102a043c0c3003c012c00b801a800f001e00
abbrev c13_6 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_6 hosts14
def b13_6_0 := c13_6 67 0x552855596f7565d01596f8565b7d58ebd56581159728601a09806925ff7e17fe105ff47d801185529758069a601a6d806775fb3e97e780600465805a75c75257e7785f9e41801316019fd801305fe2997e3cf5dc8e8784db1d01fcb80c46d42112c583e4901e07100490084e4d030340d2b210e8483d38c546216042148c352a4229a46328a650c423164040840aae441442a8080a809443488489149a192407f81c1 0x20000000000000075000000000000003ac133ffec8f77f8dffb5ffce1e03de37b7fb8006d7e1c4879f7e44dbfd0fbc6bea5ffef34cc006b58876ecd3311111dc00000000000000eb0b5390528ae6b63ba0649fa67ff08f399467e1e1b9fca79d56f01887025ed86f25a5c3ab9f9d0d3fad24ada4905737e55e29a1d678a21d43ffbc000f0ef138df10237c8168079d43bc11edfa7fc26f37007d03fc38440f3fffc0000000003780c03fe8877800df47a0580bda441e75f80007ffe2000073000000000000003a80877f78a5ff5a717f7880875a008873ffe0ff00001fe36c973f015e1148a71232d4b974b7626e22a19c0000144000000ce6910000047443bbd0000a200000a40000018ccd33300009e000000000016777780000005711247eef000b22181e668005599a18665e015c543ebbbb82880000000000590e4fe33f6fc97c0000200a24fd97fda808fd60a5e0760040fc43ec2f0f7ff7fff87a03b7c7f8439da43c01c22ffebfb50f4b04e0001080003fd941d380ab74478439f29c386422f4f07b43900007f4dd108b48b80000003d950c8419e (by decide +kernel)
theorem h13_6 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_6 := growS level14 (certifyS [(0xc8543210,0x8ba9c76452301),(0xb7a65140,0xc7698ba103254)] 1 b13_6_0)
abbrev t13_7 : Nat := 0x10b004701c3003f1434043c0c3803c003c012c00b801e001e00
abbrev c13_7 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_7 hosts14
def b13_7_0 := c13_7 34 0xaa8ad803bb601a5171d495ff825e00d7018f030985d0900853fa88404387880de18623045a88965c1c60b84360a005615e42fe85d8875228243cd0088a7112e254c489280ff 0xed6549961e15e6c79a3d5c24f1040ca3ab602fcffa20fd003dcce2d13ac6c9439d5a71bd0c2a7d48b772220000000a21110000000a62295ddde014666528888805711137ef0000b221b022000145110deef0002c8000000d77886eeeef02c888800310dfdedfac1497e4124244e12dee858ce08a0040851fe8f0cdff86f06b7803c803dfed2bd41e85bf60b7fa07f8008affe200c4d4c94188011748c090dc0703210f5011fbf8a4c83f737efa01c93550c8419f (by decide +kernel)
theorem h13_7 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_7 := growS level14 (certifyS [(16,0xcba9876543201),(84,0xcba9876453210),(0xcb8632,0xbca9678542310)] 1 b13_7_0)
abbrev t13_8 : Nat := 0x1c1004f00c3003f103e143c1c3003c003c00b800b800f001e00
abbrev c13_8 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_8 hosts14
def b13_8_0 := c13_8 15 0x1e00de018f03100a1026067a00910b201dc0a08839200b02bc8048231 0x222200000014444400000014c11158eeeef0ba229ff5ddde16439b564738d25f4c033ec1e8fff7ff108ff54bccfc45c001b5602e08738c685035ffda0001efd720ffb114c49f40cc2608f8aca4 (by decide +kernel)
theorem h13_8 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_8 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(0x97b65342c1a0,0x160789b3254ca)] 1 b13_8_0)
abbrev t13_9 : Nat := 0x10d004700c3003f1032043c0c3803c003c012c01a800f001e00
abbrev c13_9 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_9 hosts14
def b13_9_0 := c13_9 94 0x17fdf55ff7dd2e2e5565be9596df5ff83d7fe07565bc980692601a0960637601a51552a2601a018069a58e4a129602600eed803b955285d63943601b21805aa5c744d803c1601a450d13b7803bb92ab501cb0384e79226ab4780676cdd1e1df8b80c4af1c1140e078184c2e0064f70b2b50821d8013da8784ec1201027d0050aa101bde4caef0c2bb9531528982532322b4586bc0eb05c20786008c00511aa8b16865a00911924705462b0bb615e21e44368441074bf0879c16190d2a195168914914e230e51189437402a20d48908b592812451407f900d 0x3800000000000001e63fc0001e021c0077c83ff7e221a21e73803bfe807807f8e39bf1045fd01ef33bd822dfd337c4be399bcb210ce4954c1d4f046de12ff10aa3cffff00003c0000de915481562592c675dd57fd5378da74e2e5e403bfe191cd74682ff10f79b937c0003ffff1000039ffff00003c0000de03e8155fd6be8d6dfc27ea9ca5418e7fffc0010ef0f33f2d281ddd4e7069446c5d519bd421be5edf22365ff9a9cffff80000000006f05e603df43e1c007b28f40b017cb443cf2fc08ff7bc43c4d67ffd8000f00001c6d938ad2e479ccb8fc000001de10000007e2100000009614999ccd096aa4460c664a8888804f4eef000082fcf000008731084000238aa444d5e051801a19a204b97886640013c456bbbbbc288a7eccce6851155220627ffdd5dde1453bdfb39998571997cc666853dbb50ee66615efde0000ec403ccbf009b3351110402788995dddef02d910000000002d80000000000598b1fa6bbe052ef3cf034f1177bffc083f79180900093b987a05823f00500b6004c00f0013fc2012c003c031dfeef30def8fd85a0020f809812001dfa1bbd1010f0f7f0804bfcfc07c045fc20128007805eaeb0d066fd0025343db58723dc0181b80078006f4b65aa43dc28af0c1ef0e021b1115b822421cf00f010d7d7ff85a0000840001080103e193c4fc623d780cfc39a8d61d81ef45ca093c8f000000076950c8419f (by decide +kernel)
theorem h13_9 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_9 := growS level14 (certifyS [(84,0xcba9876453210)] 1 b13_9_0)
abbrev t13_10 : Nat := 0x151005f00c3003f102e043c1c2003c01a800b800b800f001e00
abbrev c13_10 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_10 hosts14
def b13_10_0 := c13_10 28 0x3841bc035c063c0c440920142032549a4840f9434d00c81b7a0e621c48809005506a06bc148900902f604fc11880bf079e12243248181 0x44344000002888800000049088800000053bbc1e0000015c44384000002c8888000000511a32bbc66f05b000000000005bd85f9eef4572ec783fbc39fc41e40b11d005f306b00108639bfe81cfe88029be23d81ab5ed8190f407c85f6c47ffe1b0bd752205bfffc00c600008fb903a19506b2423a000015fad90586fdee8845a45950c8419e (by decide +kernel)
theorem h13_10 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_10 := growS level14 (certifyS [(50,0xcba9876542310),(0xca8741,0xabc9786513240)] 1 b13_10_0)
abbrev t13_11 : Nat := 0x153005f01c3003f142c043c1c2003c01a800b800b801e001e00
abbrev c13_11 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_11 hosts14
def b13_11_0 := c13_11 21 0x1596557803d4063c0c26174240222043878855403a07ac880817b035e08c4148854f048240340af8181 0x1aad159f760a2f32f2400000010664200000014c452bbbbc028ccca5111100afe000000e4ccc517780016d2899079a36a5fbbc37e5a2286aff5fb88fc39aef8c4554423a0dc3b8203c624f1297686fc00bfae1e0b500108d7ba2418827a905fddf7d2ca45950c8419e (by decide +kernel)
theorem h13_11 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_11 := growS level14 (certifyS [(50,0xcba9876542310),(16,0xcba9876543201),(0xb9a8c7653120,0x798bac5641032)] 1 b13_11_0)
abbrev t13_12 : Nat := 0x10d00c300c3003f10320c3c0c3c03c003c012c012c00f001e00
abbrev c13_12 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_12 hosts14
def b13_12_0 := c13_12 17 0x1769f63c031e061c1c09f2e1012c404980880d32a2c2bc2048077088205c48029131 0x17dc83ae150369ccbe88880000002988acceeef0519a7ffde00053795e00880015f6edb3111105711100000000b244cb33bbbc164b87f3c44abe5f3c6cb86704b0727ff80092ff8000c50006c000ce70530839020020be414902aca4 (by decide +kernel)
theorem h13_12 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_12 := growS level14 (certifyS [(186,0xcab9876543210),(84,0xcba9876453210),(50,0xcba9876542310),(118,0xcba9867543210),(0xc8534210,0x8ba9c76325401)] 1 b13_12_0)
abbrev t13_13 : Nat := 0x154005f00c3003f102b043c1c2003c01a800b801a800f000f00
abbrev c13_13 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_13 hosts14
def b13_13_0 := c13_13 22 0xb1c943c01f0837806b80c7818b10642204900a101a15680948808c71200a073d02e8291815e0a840b780bf 0x34331ce6bea35e65e7e000000ec4344000002888800000049088800000053a21c45e80053533ace860015c44384000002c88880000005172bbb0593d597c003c04370a48a91b11c07e60c604715ee769883f87dd44223d88aef86e000f0067fdc321780283f3a8842d037a9062064ad9a8a3 (by decide +kernel)
theorem h13_13 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_13 := growS level14 (certifyS [(66,0xcba9876523410),(16,0xcba9876543201),(0xca874120,0xabc9786513042)] 1 b13_13_0)
abbrev t13_14 : Nat := 0x155005f00c3003f102a043c1c2003c01a800b801a800f001e00
abbrev c13_14 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_14 hosts14
def b13_14_0 := c13_14 24 0x3c031e06130b8088124021c3d01481db28e6120542c81e70542502411882910aae0944802815f506a88741d78181 0x1111000000053115aeeeef0a3332d0444442b888708000005974d0d2590da97e7f0097e08a187dcc9423f1844b86f005087ffb7f037b2ddb560ff875c60888a09878b5c23c32011e0f78017f5c3c16a00211ab748831027a1062469da835fffe020dfd93b61a88be6d38c4645950c8419e (by decide +kernel)
theorem h13_14 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_14 := growS level14 (certifyS [(66,0xcba9876523410),(0xb9a8c76530,0x798bac5640213)] 1 b13_14_0)
abbrev t13_15 : Nat := 0x10600850043003f1039083a043c03c003c003c01a4016800f00
abbrev c13_15 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_15 hosts14
def b13_15_0 := c13_15 16 0xf006f00cf018f03027a7809f403c2750880def2f5434c879a06f200a219407f88e1 0x8888000000511110000000a22220000001446658888cd0aa5df3d99ccc2b8ccbe6733429ff7543b99985966657777bc0b24bdbdf146df2f86cffa9008e378ca2877d8260382c12bc7125999ccd06f2ea550d9f (by decide +kernel)
theorem h13_15 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_15 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(0xcb8710,0xbca9786543201),(0xba7621,0xcab9867543120)] 2 b13_15_0)
abbrev t13_16 : Nat := 0x15c005f00c3003f1023043c1c2003c01a801a801a800f000f00
abbrev c13_16 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_16 hosts14
def b13_16_0 := c13_16 16 0xd406f00c781888124028a34ad9a035046221c4240817b081306bc1488181 0x43fc00000028888800000029dde0f000000ae221c2000001668aa9117a0016c3150305a5ee5f26fa706200e21067fbff82dfde0016eb3048314000230f541eea0930007857e2fba00a45950c8419e (by decide +kernel)
theorem h13_16 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_16 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(0xb9a8c765,0x798bac5643210)] 2 b13_16_0)
abbrev t13_17 : Nat := 0x14d00c300c3003f10320c3c1c3003c003c0128012800f001e00
abbrev c13_17 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_17 hosts14
def b13_17_0 := c13_17 24 0x780378063c0c383830f027cb8402880de186402446480e701b7004420480770882050480288352202094409f8231 0x44440000002888880000002988acceeef0511500000000a21ffffbc000a7ccb00044000b62a000000014687ffbb33bc16e2f70035a37cba00002178641018f88ffbc00403d700cb00dffa07da008aff8000c50006c000ce70530839010000bc0081f1d32fc1011db2c720ce004c062cb0e8a4 (by decide +kernel)
theorem h13_17 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_17 := growS level14 (certifyS [(186,0xcab9876543210),(84,0xcba9876453210),(50,0xcba9876542310)] 1 b13_17_0)
abbrev t13_18 : Nat := 0x10e00850043003f1031083a043c03c003c012c01a4016800f00
abbrev c13_18 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_18 hosts14
def b13_18_0 := c13_18 37 0x601a498068258c2e163943601a450d13b7803b4072c0e139dc7806780c781a1ad0004e77013da91004f09d4027d00880896161a70024464e0c7200a2315859907b10d211064328959201220e407fc8e1 0x7fff80001e00006fc60403f3e201c1e7bfecfff4ffffff13aab0004fffe1e2003d9fff60003c0000716d938ae1e479ccba890000000492100000009215999ccd097321998ccc278888000000511110000000a2332c44466855fffffffef0a3bbdfb3ba205510f40800005315788ccd093b774198ccc2b8886c08800059525b826beb897df1cfd52f12c3c3ffc3700207f86efe86a0040f80f7ffc7bc3d010f1f7511fc04c07e1dbfe1aeff190187ffffbbff84500007df018586f24999ccd06f2ea550d9f (by decide +kernel)
theorem h13_18 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_18 := growS level14 (certifyS [(84,0xcba9876453210),(0xba7621,0xcab9867543120)] 1 b13_18_0)
abbrev t13_19 : Nat := 0x191004f00c3003f102e142c0c3003c012400b800b800f001e00
abbrev c13_19 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_19 hosts14
def b13_19_0 := c13_19 52 0x2fcef0b360c8a3438c02f9300d243e4a78f9c2e7f0be8f926ef0072fb593c035c063c0e2009201192243ae869a01111a38a26002c041836606dc8798181a0e60504438d03b20f620e488084b1826e401441ac1ab825e226452c829181764024118c09f84220d3c4268409 0xc222d01fa13ffbf3da3429f56fa60078791d768547238c593adfff2000009600711951833dbd4a6e8f2e724edd93020cd3bb3ffa5ffc3ffc4711edd2f36e5de433ae9b06b5a216d399795da73780026b9a63220009e2200000012422200000014eeef00000005711110000000b2e9177e741312fa4223e58a25ce1008a0f40001080083fffbc0083de8820a2211f8778818d472c6a1df4b077ba31c2f6890206297cd6066ff508601b1ccffd0e7c383be027027d50582f872fd41abfc42100f07db0601507a4effeb077ed88407445002f020df5947b86a495f40c40081f2d28103320d3f087300784618c13e3e2380001180003e08c50a6ea3 (by decide +kernel)
theorem h13_19 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_19 := growS level14 (certifyS [(50,0xcba9876542310)] 1 b13_19_0)
abbrev t13_20 : Nat := 0x1b1004f00c3003f104e140c0d30124012400b800b800f001e00
abbrev c13_20 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_20 hosts14
def b13_20_0 := c13_20 52 0x17ea6b5630d980694601a48fe21f78037806b80e20086c7027f001443a1282769b0c4608c5149ee1064218b00905f680c500c94c7400a480435be24948125024c2a887502825054167c045818307ce0dbd03b107307ae42c98590422821f2038f109a1424197900d 0x13382247e6435fc67b21466d806b987747b3ffec000f10e007352268b97f9b5ddcf27620db7440da6f6f62220000001444400000024feef0000000aebbb3dde68055b79a04866015c00000188450faf77782d8067fef8888592198006de685b100000338b7b7c0bc052ebdfc001bc495c824983be2ce20be91c7b60ed4bd3406a4b6db0c7f0804bac7bc2d0000430010877a0000020ef0fd100115dba5a86a310200076c4ad76c3dc0135a4928622c86d0669b9982db18d257c2298778619a2fa9fb0f7f80014afcfe83100307f68000187bf9cfec74459809261af325105f7ff200661b47131a23801f8006e0000fedb2e10d7766371ac8a950c8419f (by decide +kernel)
theorem h13_20 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_20 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310)] 1 b13_20_0)
abbrev t13_21 : Nat := 0x10b00c700c7003f10340c380c3803c003c012c00f001e001e00
abbrev c13_21 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_21 hosts14
def b13_21_0 := c13_21 29 0x171d1b5c7525806945da7f9803bb5da8b1736f34b033a18c8781c401101a4c0427244e186c38c4b88965615e44941dd887506420f3c8a6811d98110421f8531 0x400000000000000eb000000000000003b9bf7fffec7c4430eeb42170208c5deb9e43ee8fe664198e9cc958cbf3050d7af0fb13283ae96005885e7916ef80004f0ee91080005300000000000b3cccaeef0002b8666a2220005927ef0000833652f887bc0b62a220a75efea343b74ba2dd40d2106661681688a332c2fc4127868870008bcfffc403dfcda39a422a3ca3c19b8704c311416e062f90847802668ea9066046caf08a3 (by decide +kernel)
theorem h13_21 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_21 := growS level14 (certifyS [(186,0xcab9876543210),(84,0xcba9876453210),(16,0xcba9876543201),(118,0xcba9867543210),(0xc8b7a6325140,0x8769cba102354)] 1 b13_21_0)
abbrev t13_22 : Nat := 0x14b00c700c7003f10340c381c3003c003c012800f001e001e00
abbrev c13_22 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_22 hosts14
def b13_22_0 := c13_22 41 0xb8ea4b00d04c034a2ed422b9cd6ae6db0b8fecbc01ddc8e8f00c78184c30c3b185450162021c3c406930109c911871c021e1862306079c00522a217ac88283bb07ae21d42e7862f241a090580682210c3e110409f8411 0xa5c234d3bf26f3b3dffff00012c01e0df20a7ba001a7c24e64001603fbffcc007d476bfc3ffda800e3aac25a1b369af23b9ee384bae25c07aeff0000007621a20000014444400000014c452bbbbc02889ff57778051bb56cc444015f778000000057109eef000268000000d433351110002c93f78000419b297cce6685b000000625fffddd5de1644440018c5eddd4a1cf977fec0271e5694fa11c5256676847e6000001ef0d10e001177f808007a07f08067f6fbcbc04586b7b833800043e440ffe77e05ec5dd60c51420686af9084668eb90668026046caf08a3 (by decide +kernel)
theorem h13_22 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_22 := growS level14 (certifyS [(186,0xcab9876543210),(84,0xcba9876453210),(16,0xcba9876543201)] 1 b13_22_0)
abbrev t13_23 : Nat := 0x345004f00c3103a103a043c1c3003c103c10b8018800f001c30
abbrev c13_23 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_23 hosts14
def b13_23_0 := c13_23 118 0x35ec24f377b3d440501dee40d32d02f3440de9153901527ced57d5952e3710375356179159f85567de5585d93d42c1753245d4d6976c8f565be8d839435a7cd61f99405585831515db38102efe3d22458315260e7358313960c55184ad45d913184aef5fb3a983061567e0959f7c60e72d66c7c59b185839b2360e453b88a614cc8c9ceb5f91c574aab55f55d596f740558d66cb259ae25838da60e729585db5dc8ed0a10f200e540e5150c8324af49e0c964004fc61084291812345d80a9105042243cc07dc0112013438e075a0214053c30c6608f07640a8416922e64998835114630a44d864a0ca460039c80c7e06dc4c121b7432c86284c949a28b15262c26528cb11960a2846d24cb8934270d62558aa711622681c5 0x1000000000000000f3000000000000003b800000000000001d400000000000000eb4fd43b2bbd00f37cb02bc4d442ff139800000000000001d6003477ffcff9c1ce7ff2e2000c0190779d5a001591325c9de00000003bfffa6f2a97ffa97f369473000000000000003aff000030077fd1b6348fb7fcf9f18d7acb70187385d9cdfffffffe2001a6f000000000000003ac00000000000000eedbfffe802007e4e720000c00dfbf46dad4f10f678c26e9df58245840042220ea7dba9bffbe5c0d7d587764bfde4e0e6f76bfff243ae8a75ddfc00643d1ae27387fffe7f0817e9be44c0004de984d38800000000000000ef6186f14f8fa7d9c479e61b80a15fe6fbfffc3e8240018e2fffffd00780ff1c5000002ff87f011cc8000002fb7ffd1cdac43bb46565c02771521a46d71d5fea7b2900016bf5dffce3c6bfa003fb45db6b6d909f2b13e67b1be370803bf4c0e200000000000000751ad589c86cc45f3af7176f7ff9b0ccf0e8bd7ff3cf4c6000000095fffe6d0000007b2fff936da399b40b9f68cdeecab7c732da20d7dd604001faa5d8daab0a12aae18e3cedbb9b47aebcce76f8dd1ffffb50378000000000000007933a6624bbbc5e8739a230e6d467618e275fa974571cc46bbcc7979de013554a2188804f111000000053ab2cccce7053fddde220413c800001898cce355300afdcef0066462200c5443b7400028a2237db7e0157bb800188890003111000062ccd0be21ee0b6888882d00000062000000667f913bbc12511204a15ddc0c511204b540fee99dd0b622200067bbbb8443d02bf777803111100529e7e5764e465d0da46fa1efac15e3d88e0100f86ff8680f48445bcc224fd388c1788e57e457877651084b003ad91ae29c454fc80520b606f0e4fb004a1440fd803429d3a49c83b04433d073e01fe178241051188e0fdef00e75020100ec000c8ef2c806ff2c01385163d8c41d08d9ae42283caf7a04102b970d711ca1790afe16697a08bee398c0e45950c8419e (by decide +kernel)
theorem h13_23 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_23 := growS level14 (certifyS [(152,0xcba8976543210),(96,0xcba9870543216),(84,0xcba9876453210)] 1 b13_23_0)
abbrev t13_24 : Nat := 0x15800c700c7003f10270c381c2003c0128012800f000f000f00
abbrev c13_24 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_24 hosts14
def b13_24_0 := c13_24 19 0x1e00f841bc031e071004440b0e3220a12140edc39b201a0c7e04f82810483008405f8181 0x7e000000ec43440000028888800000029ddde0000000aef00000076ac4244466685dd7fd89a3f0d2e80400291003a6e689245b4370761c635b0223ffc3f831ffdf61680283f928442dd69e216ad3884fd63422ce45950c8419e (by decide +kernel)
theorem h13_24 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_24 := growS level14 (certifyS [(33,0xcba9876543120),(16,0xcba9876543201),(67,0xcba9876534210),(186,0xcab9876543210)] 2 b13_24_0)
abbrev t13_25 : Nat := 0x34c004f00c310331033043c1c3003c003c0188018800f000f00
abbrev c13_25 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_25 hosts14
def b13_25_0 := c13_25 33 0x60c5518314c59b11901dee60e65d7723a3c035c063c0c0636a027e10353ddd82402840606782c180224015008d0c7400b19148fd84c5038245046208c050caa09c60a080ff 0x229a45b857e4b9bc7d94bb685881b8a007bfc03e01fffbc4473ffffe000780079bf3906bdc168d37b7710d1000000a22200000012422200000014c4cb57bbbc14dddde911110574000001a888757bbbc156644c311110571110000000a2124377de000b6a00000c4c1c655234065f0ef00f073adc3f40761de1de0e40041f3f1ffc0411ea3f2d7308a780000876dfb3f01b94f03019fcc19406fbc03c00e47c84704847f4615e2422f68ef20d75d9e990c8b550c8419f (by decide +kernel)
theorem h13_25 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_25 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(152,0xcba8976543210)] 1 b13_25_0)
abbrev t13_26 : Nat := 0x15900c700c7003f10260c381c2003c0128012800f000f001e00
abbrev c13_26 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_26 hosts14
def b13_26_0 := c13_26 30 0x2e6c6cb9c873c01f08378063c0c2618209c68844088250e2e203601081f309ce0604240b1012212079c1109105600a40540ed828108120c7e08280df 0x10eeff0ffef1100e343c2b5dec23c5fde7e000000ec4344000002888880000002988ad77777851aa7fdde6f0532ef68aa86615e5bc9d5b3fe65fdb85c21a801f8006f3307887445fce1b03022d026380d7004e21da42fddf9c2b2fcbf103b2a4d598511f8a8eac37fbffc16feefe0b561c2a18edd5d0e11174c59886a25c7ad7a23fcfff85e0000fe770905e048dae6aa3 (by decide +kernel)
theorem h13_26 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_26 := growS level14 (certifyS [(186,0xcab9876543210),(67,0xcba9876534210),(33,0xcba9876543120)] 1 b13_26_0)
abbrev t13_27 : Nat := 0x311004f00c3102e102e043c0c3003c110c20b800b800f101c20
abbrev c13_27 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_27 hosts14
def b13_27_0 := c13_27 110 0x3cd2d4f34be56595455e745c0f0d7508b3cb0cd8305f403fe8f2f0360afa58314a55f6858347460e4e9830b060e4ed0186a3f2e89830af60d1c50188260e61101d4155f6898505e15722185334157d79fe2efd942ba57a2fcf22c1b7e2af5922afb0a0310ac1c992af96a399131dcfb679a4d2ec928c1cb49ac362ba853306154396598e53b4c24fd3073a4c2575ab2e84395e03068b280ea520297ec25000e53c6c1c74ae95e6bc5ffa16ab08548e2147763a8cc046d400f92401ca30070f612e9a41d32c0783a245068204fc0c0c00504620614604d0b38176490518cc691cd125a44368e711ba22cc44b88ce11093a0b5488284b9029211e66189d31443a8a6434c82590d2a312534686cd 0x20000000000000075000000000000000f2000000000000007598c010e8f20babcf273fef170df4544e79633eab004ccc99e4a730f548e2cc3a77c443cb3c51d93e73680000abfe205c0f3fbbb8f5ac724827598877669403bece39f03844455b7c1c4bfb63ba4a741a6f800000000000001dc00007823fffd81cfffff0fb800050389ffff6000000007181ad7e7e5280c2f9fa8a4e06b1037ffffe1f70000a071410feaf1103af0e2bef0150eefc510e67fffd800007801c600013ffffe600389fffe200001600712e000dff0dff26bf68fff900790073a970006ff86ff935f68fff900790073988e0ccdf3cab3e715ed8e8f17f0c101dc2bbb8f66b5247677e29e47dc2a1178e3dfffe001c002652b4370c7a48d09bdc00449ec8dba4388ffff700005a0039e60073fff5ea111d438df7532f77866772bf3ffec0c0014e2b9c382e627a1d81e43b107496cd72f0ebe64709d4d2a39c3bcaff8b00430049b6bc7c6a12044d9e774cc2b2e4c16acb1df89fcba40960b1a77c6dffe80137899be723ff8ffe53ed38a9120a0778f9c139d1b1685340cbc439f8000bfe71ff469c1fffb00621831bdf0c4d9136b22f1cdffffa000000006f1250ed911ffdf36876e639ddc6ef99d4540ffb728ff8b38e2afca110300314ee07fbee67ada21a7544c2bb56322a3fddc43ee000009a2fffcd000964000856e89190804f510edd0000a2200000c66699980004f6377bbc1eccbff775561540000018deeee111160ae0002006611100066a6730910c02bfdeef05e1110468000003510000062aaa3997800166668dde86f057484412d554086eab42dc57f6438984975ce1d4e0effe274a87b8564eff62382c484cb8490dcdba6c093a1690a4c97e580eca9d305b379871077f4ffacd0459c40616fcb202ce08e9e48001b80000001dc737f8039b8b7e81a874c343104a2dc1d11cce49a70ef0f57c86adebbc10e708a07787bfc6d321445c1f8201a825b2586e08c50a6ea3 (by decide +kernel)
theorem h13_27 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_27 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310),(0xb7a65140,0xc7698ba103254)] 1 b13_27_0)
abbrev t13_28 : Nat := 0x10e008d0043003f10310832043c03c003c01a401a4016800f00
abbrev c13_28 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_28 hosts14
def b13_28_0 := c13_28 34 0x180694600ef18069158e50d803bb58e4a1806e258c2e1680e581c273dc6879a1e03130fd0781813e5c0718d087418880488081c65804fb25efdec29c45a882c148a229544b88209246e20d407f900d 0xf199b4b1fce701a1f75dccc57b207e61ccfffb0001e1e0038809980569090759d4f31498c359ae493cb0ff4f00cb52007176ef1759e60edb67b69539369d36cbdba908000000490ad56eef04bdfe08222413f6d28888804f13bdf000093ff50840002788cb5555bc157ffffff8047775f9e662015ff7543111105700000000000b2fe00000e7ffbc001c9b30fc445e0592b9d866ad6e97e499e6d2a24f1f067b788e3dfe21be23800f8086ff0cbbfb845661089073febc003500002382fe169b493000000076950c8419f (by decide +kernel)
theorem h13_28 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_28 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(0xcb8710,0xbca9786543201),(0xb8c75342,0x78a9bc6325410)] 1 b13_28_0)
abbrev t13_29 : Nat := 0x115008d0043003f102a0832043c03c012c00b401a4007801e00
abbrev c13_29 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_29 hosts14
def b13_29_0 := c13_29 66 0x300d04c02f9300d90c01fbb00dc6c033bac7142c033fb00754b1c98b00bdec018cb00634c03682c710cc0371300814c01d4ac7250c01f7aff52eb1431affae0bf25baffcb0b180b2ffcaebfdbfaffc8aafe0aad1874b4072673c4b033c06261e8087f5823f2c07d4842285213a9503c0c130ae18e2d80ae70027d011009101027d9043a0c17220a245528a950d02906412089b112e228e491b8835241203fd668900d 0x11101d4d5ddf2bce332afe672a220d44f6447de17e01e5dde7df60081fff868901dc43fbbc030ecf138810007b95657f9f3dffff0000000001b4ddf745536609f9ccfffb2001de2cbfff4000000000dfc42c3bfd0147ff3bbdac3f411ad9fea60185f0911ccd2fb4b002d00038d76827a7f710801d7ff78008000ff1ac443bbbc50eeed38ed00f2df0c2431fc0303fd13e1bf39800f00166010971d7bdf7ac59da2667bede3f6f0e21c13a9dc01f400c0f13f3d800000000000001d602fcfa001fe00389fd0305ffe01f139fff07ff8000ff1b5b820be707950b38a4067ff54d8c77710c84816ca51111008e3bde000087f508800023ff780000005114bdef000932efdccf00960801d11000063bffc001bfdddf0007f2f19548002788ad56eef051113fbaef802afff000ff08e6273d5550c2b887ec0880005900000000000b37eef000762223f5ddbc164c1e70d013f25ff3dde32211c00bc0037ffe00001e80003ffbff43bc45002f010dfd996ff708a0000001bb30444839ff7e001a800011b33cd2d0f5f590c01324d55667039555332072950c8419f (by decide +kernel)
theorem h13_29 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_29 := growS level14 (certifyS [(0xcb8743,0xbca9786534210),(0xb8c75210,0x78a9bc6243501)] 1 b13_29_0)
abbrev t13_30 : Nat := 0x44100c71086003f003f0c38183803c003c003c00f000f001b00
abbrev c13_30 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_30 hosts14
def b13_30_0 := c13_30 26 0x401142701bc033a063c0c18fc15c6030a7869f0c761af035f071846908ca804480480ef21ce80141ed8221843e1076080c005 0xd64eae0d406d19379dde00000013c44800000028888000000051f3327cd0000b23e25f61bde165400c01057ae5fbb78786384bef1f09c2041f866b8c072160413ce23803ec219ef1f095ff7900cdff190ad001805bbbaa02d0f2c5e43b0ff85bad893474882dc0768528000460020ffc0d8892c8f150c8419f (by decide +kernel)
theorem h13_30 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_30 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(152,0xcba8976543210)] 2 b13_30_0)
abbrev t13_31 : Nat := 0x391004f00c3102e102e142c0c3003c1104e0b900b900f101c20
abbrev c13_31 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_31 hosts14
def b13_31_0 := c13_31 111 0x8177e2b2cacb366b306152ba852aea516acb02a05c1ec1a38a771149dbf43093ee81704ac3f44c2942306160c2940aed99cc29453060bec2934b073aac29ac2b09dec29b9b07274c29bb307276bf67930615ebb5edab2ca0b35f1aafaa2c1a3a306294c24fcab2ddeb365dacd90ac1c98b073a4c1c99205e04ac29baea65ac29adb071d4c24ffaea116c25742b2bfeb36353071c6ba9b1b093f4c1a2cacd724c2575ab2de4b35e41ca128c1c70b07374c1c74aed966acb26b09400b83402c3fb0c1c9a2ea6fcc18552453108c3c60f3cf03a8cc01ca784199b0063b216a6c80a08231027f42ce09dc0bb201206062608c81c59231c5628a6c948b21b44a6a947509ba11e416ea2d92a6a12e425a90f588b3096434c86cd 0x1fe14efe29e2d047309154fe38921a93aedd57e43edb4aa7121a7fdc1240166b92c7eb537fe519f41120f213e3e938c7c6f528bb267d0eee0a02ba0cf66503bb6bbb65e539e0e71a603cc4393681ce23b2131bff156f23bd9b7c014025bc00ef50c9fed875217875e17800877800887368f586d426718d24570a7a8d9d4d0e61b7fffd38f37c9c4964000001c2834ea00013c11effec0e6dff62021600946d400c2fbc0c00807391f3d038e5ff8c73b43bec14bffc636e4bc413eb4003a39eb54c5522332ac7114ab3aaddccd547368f586d426718d2d040a843af2bbce77e0d7ea8869426d32e4f79e17274d3586f4463deb61a3bde6333fce5e13039b236cb9af283947100003bfffff000e2bc46074a23af437a50d5964b26c699d752ff9cd5902b349d5f4e3c6b2ab539d2947a87473d040ee8f7fefbbbe4ff9c4f0a7403cc81e34b77c3a261c3088dff7fe27b83fa806752921ea43df83e873f74fd81f16eb936cb5a73bbc768f339be35861ac662635c00041003afff039a49aa2892868de9d5f6cd7676543b1a7708d3003d3b7fb33a9e690ff700691093d827dcff19de0fa91f45a86a9d36e4d34a592de320b2f407158de0c4d26db053ad478a36a3338c69b41a0f24150ba369dec01600eac68de529ceffc4d41c6d6003bef580a818e23e1be6a8a9306ce7a5a47c2cac1233f8dd2036cfde25398b4d337c4dab669fb80089b4487436bed6ddf3449e135c4fd6fcf0d21fd39eda3a1ee796edf9d7d844981cbda43677c4b0fba56ffc31bf93008d0efd098cbca0df15e7c8f5cd21ddddf009ab7444840027918880310ef190000053132c4eeef053100000332ffedcef00a21fde441e041654ce91221805710fa000000a21133f98cde0b6108825000042400000c4000005b552ffaaacd0b6220000c62c6ce7cf70cbb86862f3023f707c006e21c00a00239a472e6441aff4df073768ed9077c52f87010414402700033fffff7fc45e2bccd7511fde4ffd38474f28000deb1acc81c946cac01d8260ef9e88e0000fb5fe93a1d8876262288e0ace6904a3 (by decide +kernel)
theorem h13_31 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_31 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310),(0xb5c493827160,0x45a3210bc9876)] 1 b13_31_0)
abbrev t13_32 : Nat := 0x394004f00c7102b102b14280c3003c4104b0b901c200f100f10
abbrev c13_32 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_32 hosts14
def b13_32_0 := c13_32 99 0x15834235e208d7b5760e4f5830a95272cd7528b55d33958ebd5639b1852816149a985350562f918535356186982356527ced49e996127fd49c995daf04d6a29614d51584f135e99d58ec060e46958be75daf6cd676b35e2055965835ed6975294527e318345160e6c9849f95639bd838ec5615098392255c9195751f35ec258391955f2dd830616149a5852846109555960760e345838e3612808d6a4435a545842585d49e55852760e3255965560e4d1830b24883d47e9551d46400e53c0ec6801188a2f5ca83c4d0088141027f04be057818119038b15690844d481a9b15232b4c5c61a8b37342e7054a4b929487a94b50daa13d714682dd 0x4ecfc01bffd9378ea4cfff3000bd00379ff1005fffde223980000f057ffffa39893733353756d35e7d7245727dccce6711a8cac82e49c59a228df272e6a9ce9daccff1455331ccff8802fffef111ccb800001c37e001cda3fffff1e41000ea2eb109d60b6f06ddd14ef629f49107337e9b5be3433d4730e2ff4e1e94d4c73c2882ef8d843e9be980f310e4e6fa388ec84c6ffc547a0ef6b65bde388f7c13bb4e441b8b5060c39907e6c78abb334714343270ea23598e312c6fca5778911c7404236b02bbe671fe1fee0011fee7329517c526c76c43a943c9075b18ffa6795ff60043bc00a93a930b514cf7a8a70effffffc40000000e71080080005de8d64077fdc0007ff8e6901c02878fff41c484bdf83cf840caf4c62257e1bf18e64b398585fa40dce6e86c8b47b74b40e6d43ff4e9e24246d12bc5ebe1ddbce73a87b2c6f10bf531df5777e7f8a288675e45e7783c5938e22d0d43fd2c9b6378c78697437f7c08ef0f4ce7dd9b0ed1c43c3dc21b5befe6f71a21f861cda571de400d7f33c26b8da1c0000261fd92ce6ba3b2f2101f6c23ba64498d8a10945399ec36447eb4c8bb3d8289c4c6f1effc29f50001609a8fff638fedf5871f0a21039cf0ff35a39ceea7145c203bac3b0136e83f9f5f9820d4ded04382d4ad32d1c64494762505f358eb9df14b88d46dc6da4773787c8bbd90f200007805fffff9c4bca0df15e7d0edcfdf80000004f0004c000228778c80000298952223380298d44001997fee55f00511010f220ee0b20002006611100066ea6f0910c82b844c7e73c002d8000216000006355320bbabc0b7163673e7f865dbc82166411c5ae97d1047b8850c0dc3860c41c95c32eac4151248aa1ed579d99a1140000e0020861652ac21fbee30411145abfac87afb5c50661255007210efd58f52588aac45d50e7d6bc7437f878334422e953a786e0ac588e6a3 (by decide +kernel)
theorem h13_32 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_32 := growS level14 (certifyS [(152,0xcba8976543210),(16,0xcba9876543201),(0xcb76a5439180,0xbc51067a34298)] 1 b13_32_0)
abbrev t13_33 : Nat := 0x44900c71086003f003f0c38183003c003c013800f000f001b00
abbrev c13_33 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_33 hosts14
def b13_33_0 := c13_33 30 0x3073b8c1a2c27019d031e068804606920182a1f9871b0d7c1c6050489b842d04c20b0431cc43918720f6c20ec10109b211e41eb864d889a00e72013f 0xbfe40001bbc4004798c78372500368bebe800400000029888000000051bdde00000015c510eeef0002c8666a2220005924577ddef0a3242000aede0b7afb779a65765ddc1fe16872bd29508e658ab3562380278006fa94ef08845c59e40bedfd7f21ca777de19c000214e1089073fbffc2d00107c000000cff0804babc07c03dfae3dc3e22ef08b886e70b29066d0036046cafa8a3 (by decide +kernel)
theorem h13_33 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_33 := growS level14 (certifyS [(84,0xcba9876453210),(33,0xcba9876543120),(152,0xcba8976543210),(0xb7a6524130,0xc7698ba210543)] 1 b13_33_0)
abbrev t13_34 : Nat := 0x54100c71086003f103e0c38183803c003c003c00f000f001a00
abbrev c13_34 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_34 hosts14
def b13_34_0 := c13_34 27 0xb36389e018f030e0e840418f8419100bc34f06db0d781af838e80081612012802487384e1400a24e41ed8221843e2074234c005 0xcc4eb624bc8f193791110000000531158eeeef0a3bbb4e22222164427cd00009a800000350ef1610f7785b3097db7d57997f84f84a1e0213c335c60390b0209e711c00210c00814198dc23c19a00d70b7770085b0020843c81770ec3aa8cc9024a71444c39a3a4416e03b4290000230e40200111f4ed8892c8b150c8419f (by decide +kernel)
theorem h13_34 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_34 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120)] 2 b13_34_0)
abbrev t13_35 : Nat := 0x54300c71084003f103c0c38183803c003c003c00f001a001a00
abbrev c13_35 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_35 hosts14
def b13_35_0 := c13_35 24 0x59b2f0f00c781870f101a8404ae58865e1a6436d871d00181e7002500483d704c2048488f881d082248042309011 0xd78d7582e06e9997911100000005344437bbc000b200000035555888880015dd23ef4f832e5fe81fc201e97b81a8f825976a6486e1a0613cc2380003fff3ff867078d05603be02d199f245a093e8c3c440453f4ac483b40f70520000460000f80003e000000c76ed8892c8a950c8419f (by decide +kernel)
theorem h13_35 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_35 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201)] 2 b13_35_0)
abbrev t13_36 : Nat := 0x54900c71086003f10360c38183003c003c012800f000f001a00
abbrev c13_36 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_36 hosts14
def b13_36_0 := c13_36 24 0x18069a600458740d444dc1e079804a93920181b628a440e882561af838c0a0840904c20b06080887907ae293409fc025 0xffffffffff110e398f360f8d740da2fafe451de000127f6b8880004fbdde00000015e56579abe00ab77570ca840164915df77bc28a83189382e5cbe75ffb50105b97c970edfd3bcb388bb83fc2d1eb3d3f50925ad2f5877a94ef08845c59e40be6ff8fa0ee1fc2018ebf01f00f7eb8ef0f88a2c3d630e74c6f9d9c8b150c8419f (by decide +kernel)
theorem h13_36 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_36 := growS level14 (certifyS [(84,0xcba9876453210),(33,0xcba9876543120),(0xb7a6524130,0xc7698ba210543)] 1 b13_36_0)
abbrev t13_37 : Nat := 0x891104e00c3003f003f142c0c3003c013400b800b800f001700
abbrev c13_37 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_37 hosts14
def b13_37_0 := c13_37 23 0xf68ecc1cea1002b29a063c0e1008c19618f00140c08141a076440609b84358356126432c82910463027c20e844d 0x1881a67ffd8a6ef01fefcb30004eb22203cb66c1b92e7a34dedf622000000014c00000000002cc92658266e4cbf7080628e89614622b261272bdc0f0ed329a10ce39a0121c80303f8bb000354000236c160541e800007fa08e007e021beb18f70d6feffa0cc834fc21ca01e1186307f8f88e08c50a6ea3 (by decide +kernel)
theorem h13_37 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_37 := growS level14 (certifyS [(50,0xcba9876542310),(152,0xcba8976543210),(0xb7a65140,0xc7698ba103254)] 1 b13_37_0)
abbrev t13_38 : Nat := 0x199004700c3003f102614240c3803c0124012400b800f001e00
abbrev c13_38 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_38 hosts14
def b13_38_0 := c13_38 27 0x601b21805e0601b297f5ba4951ecb80c7819ed92428e450ab0d708120a04208a2e3090229c433d8865240221e436b88ad024209bc18f881d 0x3fffc00000f00037d80007ffffe1fe279f0274f86eb1048a3eb2c399ef2f441daee196caaa6614422200000014c22657889cd0ba5c9da4b40bf2fc8387b8841beb2e01c11c393ffc4047400aa009fdf0f0b400610bc0427c39af1c520ddde79e1880083e1f86017b2fc0f4041fe81fe0022bff4c03128b1543300d1c1c609200004604e72a8ca3 (by decide +kernel)
theorem h13_38 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_38 := growS level14 (certifyS [(67,0xcba9876534210),(0xb8a7c62150,0x6879bac043125)] 1 b13_38_0)
abbrev t13_39 : Nat := 0x991104e00c3003f102e142c0c3003c012400b800b800f001600
abbrev c13_39 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_39 hosts14
def b13_39_0 := c13_39 27 0xc03493068b2c1cb49fc2fa97dac0781a647108a4807144c005030341cc0a0d03b220220d60d58a59052204fc118c09f103b08441a78409 0x24dc10a58e0a4981e43ffffc000f000f3c9d9ec01fc5fff28791a08d82ad37e229beb6f18c880029a2aa3c5568059100000335334caaa6015dd37f796bfaa5fe4820e2211f2bdc0f0ed2f9ac0cdfea10c7340243900607f1960006ad8300a83d01003ef511f5947b86b7c7fd06700004641a7e10e400f08c0001086304f8f88e80004608c50a6ea3 (by decide +kernel)
theorem h13_39 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_39 := growS level14 (certifyS [(50,0xcba9876542310),(0xb7a65140,0xc7698ba103254)] 1 b13_39_0)
abbrev t13_40 : Nat := 0x3060085004310391039083a043c03c003c003c0184014800f00
abbrev c13_40 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_40 hosts14
def b13_40_0 := c13_40 12 0x3c033c063c0e8719101bc4b78804e0c781cec1ac2309005 0x8888000000511110000000a20014778ccd0b7ffae21cccc2b99995dddef02d82d0782efb0cbe6900e18609615e240c42383bc2fe1d800c21e1dbfc1a8616384b4a5 (by decide +kernel)
theorem h13_40 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_40 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(152,0xcba8976543210),(0xa2b1c0,0x129876543abc),(0xba7621,0xcab9867543120)] 2 b13_40_0)
abbrev t13_41 : Nat := 0x306008d0043103910390832043c03c003c00b42184014880f00
abbrev c13_41 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_41 hosts14
def b13_41_0 := c13_41 75 0x4b479165b9c59ae25836ec4b3c2d663f14034392d0f1201f91103a5587e6501b1560dc018508261425dfc8efd9ca4081ca50a02c1ce4305cf8b3630b06dd280ee9a03bdcb363e307360c256fb0738ec1cd9306df091212a0d358854b00c759c071f7005e3c0760d80d25e035ef0f099111a1c7039c879900503c303d845e25bd772af2d0b44120744804d0d31983431c262a0050582198523483610c923184622864506920d442b8842d8a4a159409c8c25 0x400000000000000ea8ff157e8000ff1c75c03aa05fffc0477800000000000001dcb8007aa437d581cefbbf9f3735e4a077ffffe780000001bf4c047bfff001e6fa5b3e7190240af3abed406380010cb4eefcdf827ffe021a530ffe4b30f578daf67067c3bed6e73bfceffff095f12271975fbb4c40bfb1e7b9fffeb87c14806b9d0aa000001fcf07bffffffffe00006bf61f4f09afde1307b7f6e6aa4cf4e3e93edc65cfe7a0239cded9ff03c958c265de682106d2ae0d238cad7d0784739c4735002fffb8c9aed37fe0f0b078fe77af01224b4cec4e9df9fffab6a6606663cb7aff6003bee4a71b4559dfa448d14730d412697f3f81d73796ef6ef04b17ff667804b754aaaa6413c22000000014caab37999e14fc403b777c28c009eff000f108ffbbf7bb73c2bc4444019bbcecce21f0ae889825fffe05351112067ffbb7bbbc02b89287500000591300ff99dc0b2200000000016440000243e616c422000cd40175f3f35cbb22cb14d445d03e7a43b1e20b10dffefa686bee41d201300b0ddb193211c93deb437f5d4661a9561e220f43c0dfb0ece011a01c80083f2a776281f918a9da1dde54cbce1179848221ca3e956987fda487f0775ca8601bffac19c21140630af28a4 (by decide +kernel)
theorem h13_41 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_41 := growS level14 (certifyS [(152,0xcba8976543210),(84,0xcba9876453210),(0xa2b1c0,0x129876543abc)] 1 b13_41_0)
abbrev t13_42 : Nat := 0x307008d0343143814380832043c03c103c10b42184014881c30
abbrev c13_42 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_42 hosts14
def b13_42_0 := c13_42 182 0x55f5458370060c50d57d5a614225838d5404a2d2d1e4260af985275273321023d660e6c8ab5f65da7ed19eaf3cf520f26664b43c51ea4e40b0ad00d0f47acf975373614da17ece5273d41839b3403438a69166120058535047ae3d8481c4a14051eb41525be51eb925db309752325d4c89747d355ea05585d660c508d616960c4a12cf0b273e851e8b95c190919e5e47a1a17530a60e6c182e612ad7e4f23a840774576d134028d97537240d2cd7591e613eb8f26802acc816f57d4077b94970261428549f845d098174a9a406bed01dd460dbb17532540774d838c03c9a05753245250a57425f2ad41973f7e47a2d8c7b115d0914ed99e527ccd82e7b3cdcad839c7405525839c840559182e7c49f92126e261c20ac6b7b219aba81cbc10394cc37f7906c8841a8c10684a4c757a26e5149b75f21287c308470b8c1f402a082408892455a163c1c687cc05400ac064814d00921e70044160f0c3a1c68086e20d641a88ad906a9095617c023c4ce808d417822b14470d9c09981239073a095490b8215a4262c6450ccb54162a2c5252a8a1596226944d08db44961b2e0fb89930336d12a84f5fd88e2c4e109d207a66609cc18ec20b14e22c16d 0x1423d043da01e0c07b20001dffee00007327fff26c8fca01bf22fa18aec2cc06f9b6f006121fdf41de05aca79155aa671542d71fc676c69dfebff06210f6b29ce373fffffffb8738bbebf5920011cdcefed330d9e2064a0e7628b7d8be8b28ce66c085fc577eb30758fb0d3138e98b4e3b2130085de29703bad85de0aa217e69d413482babb90d338fffff0000000035c1e66118001fb01d6b32bb7183309f389334ee39f33d84deff7024090006037d7c452fee043c2712b4e6215c9d85ce3c0000cc3bf340d6889b65f6a619663b9ffff60069000039b94874c837d7b99d4c8d5d5a9ee9311ce967fee8f77714da000065dff9a033bab6cde9473ade71080e62ba0bbfc4e3ffffffffc0000d7d29a243bf356c1c47f680400017ffcea5c7bdc1ffe5404e6920e0ff000160075e02285221c8be9bfa5c0386405bb8da01ffe5de01a065bdb33fc52002c2737000397074f732a19da5e6a0fe59b73132610f6754ca600003ffd9fc65b40e1996d4e4b4e3d3bf1d6adf8544752fd037c7fff001be37a44c57777388ea03000009ffcff6758087bd7e87fff873e6bdd3da2e14c3e4b9d043ddcf66d0000076fff8819deda296f79127538c0ab2c5d37ca4c9d7fd457a28c34c39cd3e31c42f9ce780ead92f292ccdb306dd82ef3c3d1cf733ab1258b3787d0ce0ee329338854517f1c7ffffff80017e9aeb4dd0b19eb0fcdb3d2a10eb63541a61b43af43e4235b3cb5cb3eab40fdb139b4899b0b73c16be791ec16cec981686bb64794c4da7a71bc4faf807fffc003884f40788bfaf78dfd556a4185669aa9e69056fbb5050334ea45fb7388b9dc49c4740888ecac47738cd394b14dcac2039c31913280568158efffffc00000000d73ad45527a059a8e6cbcd32b62a409ce697fffe7fd6819a7f8c8ed4003894da22c0e057fd93d9c703cabd3ff35f8da5ac57018062021c43ffffcffbc0334a80eb4acb6f06e1d5260430f41ea6823ceab8bdabf144db1d600046000e00006fa87308d746c566bfd345523dae219fd83f41dde28226f4800092fdecde6b81dd7ea29fde19d0bf06194b857b6f00009088430f1effef00a20fff5e0004d14000539960662201451100006a2b37bbde1240000018a7ffeff7849000023ffee55de04b20220047bc000884c28b8cc3313210aea217dd8001451003a00000066110000660000843387c47bc02ca21765d55f859088082b50033ffac017800a803199a3fe63de15d4440018ff6677802187f8a8878490000006230000067ffca99de096a22084400001897ceab8d7a7cbe0020fe059a585ea1db2b71b70f7b490fe0ed6b005c008bc37bfc35800042fc708773827e1cc8aa215ea99ae0d600010fe8411e05004e34bf9ce023a1e0022021a00980115c023683b33fec601e8238029d5ed4a1ac022829ff4c12f07cca839802043bad2b4357f80438027ed3bde38458013b880db0d11e0456e037000aa774e406effd000350d0a852dbe3d61b9e1fd621d8011d241ae1ae0e120b41a4bb3f0471a8989968929bf1c50e7f2a82a588a0c473890a3 (by decide +kernel)
theorem h13_42 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_42 := growS level14 (certifyS [(84,0xcba9876453210),(152,0xcba8976543210)] 1 b13_42_0)
abbrev t13_43 : Nat := 0x714008d1043102b102b0832043c03c010c10b40184207840f10
abbrev c13_43 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_43 hosts14
def b13_43_0 := c13_43 164 0x203bcc80eea1e4d02806909e4cf0806832ea7087a3c2192964ba57ca791d8c1b75b07448bf6502793bebb2329e4cccba855aed4d0de1f851523cf4b98261e32525d01dd13cffb0f48745d8348f23a85d647d761c24ec0f8f268060a420f3d4960c281764645f70957ed4160b7456634f60db8d826385d6f28f3d48596e7173f98260af90356b60e6c901afb406c3567cba5d64794b0a2403481b73eeb272c14769e7fd679ff1aec382c1ba5b07382c1b7618f62279b44b072e2c1b7eb07306c1b74b06e98ba57d3063347a789ae84be7e01f305d8280524292e02c18ccb073a6c1cb42cd820ae01fa16a9682c25a140de79c221d0dc6736941b12e42e8918cd5d42e89201c85c4e82d110a8641d9c80d8565a08f92dc362420f1e219c5366024444120c291053248ca84045815e0ca414481a1441b4e06984c569e40a5484b84f2a1a24b5a06a30942924201080cdc11250a2929e1273a0a27016b04d505a81abd4e6289cc1282aea34c611a53344468c8e190aba14d429ca6a10f2a15b462ec471886a10f62588c390c72319438e8ca1 0x1015f1bec039e4d2bea4a413fc61cd7c3ffc400000000e7d003b0087783cd63ab6000757c49a7625429fe7b9341ce1f54cc617b54ac7703f3ff000bffc07360d098c759f2931dc39a0d1b74b03c6778fe9ffe4e2eec13a800000000000001d42487ff7247e1d677006008fea0f60368ff9ff7015f00039b674855fa9952a39bc2ec09bf22295398e38f03c6a16661d7e87ffe81ba4e738ece03b42d1d6b20794000023bafe0036b5865e479ac0599d5e2786cbc3827938c725e45b3cb298716f983783006f90e24f87ffe2002ae03ba4b9579a9d0198a7911fc3f75ca67fa731dc0781136c300cf31fff4bfe8f5e6514d1e98a7755c19df9cbc23b993dcb4ea26a1970eb0a031c49610d2f8ba2fd0eb41032deb9ecad07509c8251c1df4ad3ac0c800bf9067dcdf6998cce8ef213875fa63d0ca6243073ab6ad1ba920edc9b7ff7181d800001aeb6710ef8390a0db7c7d6cdffddc3a75c1a7fe4142b7c4e313ce1739016310e63fffb844e20cc69f037ab354bfd03bf0000000000000dfec0f4681123d66750ba5d2928459b1bcb07ae0728c96678bce5932d0a6587304000e7a9bb266b409ff96168e3e1bd9afc439c521c69cf1b1dfb1cf0990da08001cf53764cd6857b7805ffac06d64011c7fd6c229bd79d000000030838fe00018384e9e691acc088f080a90e2e7a041c5d0951a3b8a17af4ecca5b54ef4a781ea9da47e91e5186f0f9290c75277fb3cc653e81ad81df195016ec2d8b1677caddf310dfc5b0e33697604e2f56a6d801fdfeb7ffc81bec8e56003d0a766f2488218ff079479dfa09e87cf03d166f069634e3537eb47311393fc79ded4d344239df822a43c75024bc453383ec9bec5f23d4bcba106f99fe106f3910363af7e0ff206778911d4003fffc010ef003cbbc4443bf314bc39ca9f4b148fcf88b9801fda0001354004c00024fffed00008ee2f7cc44827885ff97dc13504810c400015eedf70311412052000000c732d11044028ce277c002188220197e0154440014c000001990666ed5049000005273ffc111102bc5fffd555c154450814fffe6031111140620026a62f88d0882ba442200d44366b77782880020a88910597f478000434f000062000084000014881ff5ba001552703d95046a5fe1617e888327fd7807620f67bc3d81fd2b3111c010e018df0d65e0f50300200ef7af44443ffc403d81e80503ece8dfc87604f0056cdbf8001fa000e001db3eeb3c39fd884200785ffce01dfff80003901c60d50fc52f06087baecdfcf0860000001be8000006f7fc80066f6790087719a20835fb75ba1ab00543bc3c0375d3714bb11ed007a86a2ece0a5e1b9a24424b213604c419bc444be22bd68a5d07fcff8444445153620c3b600ab5f89d039e99a2c0720020f807b7806e1dde30e41276cad80748aa6150c99f (by decide +kernel)
theorem h13_43 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_43 := growS level14 (certifyS [(152,0xcba8976543210),(0xb7534210,0xc7a98b6325401)] 1 b13_43_0)
abbrev t13_44 : Nat := 0xa49150408c31036083b043c143403c003c011800ac107001504
abbrev c13_44 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_44 hosts14
def b13_44_0 := c13_44 16 0xc1cee306e62c285a2a099862381304c88ab07439ea89c120a82fc17608842368115 0x330462cebc440bdc3fb5c3c404cbbec143dc3df22fb13f96ee5f4431844400289599626b3382dcaae1542320aeaaa06cd5d805d4f67fc1ab5b2ec9095619fc8c21de20700ddecbfb42412c137ace7c24ffc9721708ee8f09066164cae68a3 (by decide +kernel)
theorem h13_44 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_44 := growS level14 (certifyS [(84,0xcba9876453210),(176,0xc0a987654321b),(0xca9731,0xabc7896541230),(0xa9c7b56240,0x759a8c2b03614)] 1 b13_44_0)
abbrev t13_45 : Nat := 0xa58150408c31027083b043c142403c0118011800ac007000700
abbrev c13_45 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_45 hosts14
def b13_45_0 := c13_45 9 0x2b031e0612150f182810302088401f8111 0x21000000000a7657980945b32feb42ef2d1165ffa3fa82483d844318e49e00df1b5000cc6a89106a056ad868a3 (by decide +kernel)
theorem h13_45 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_45 := growS level14 (certifyS [(67,0xcba9876534210),(16,0xcba9876543201),(0xca974130,0xabc7896510243),(0xa9c7b562,0x759a8c2b43610)] 1 b13_45_0)
abbrev t13_46 : Nat := 0x346008d0047103910390832143803c403c40b421c3014880f00
abbrev c13_46 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_46 hosts14
def b13_46_0 := c13_46 129 0x408fc1838c95d410d839bc60dbb17ecdf60c550accc160e3998508261425d7591f2b32f8acbce4b9ee4ab36e60e6ed1eb3e35e204acd125d85d1837005cfdf92cf0b60e711853584808251e8685650858537060c52d585de4ba2b101b1560e70582e735d4cad1049840d3e984fad2b343d8527d5d8565836e94804592d0f1614221023e72acc80d810c40b0a9839c259ae015942261206cd80bb60e379839d160b9f1839b940d2b1850a060b98584800440e9559ca6612049034b240d40d57a8160e741836f860e7657d60c48d0fd22425428eb90a3b73625c80e53b23f9043964923d38484a1f03eb94112f101ec380792800bc780ec1b0d210a4ab42d980910940224444104d0e381ce0b06684e3414c8af86ce5f5c19a25d0628687454a8a19d423e947909ab15442b8837102f305640e8c484cd170486c84e50bc213a40f4a4c5 0x12fbc0043ddeb353ac724c5a3e4ec06719c6d9d2e0d89fd3ad786705c897b93398ab07def4c9d448eea79798d63c00ba3bccfeff7392003e39af01d19595ef5b4efa2f7d6b3548a8d617661f55aad8137b33eddff061a058ef900006b6fffa037cdffff152000c0711b8e002936f2a21dc5d2ccfac56f3287759821c1a0a4e58e2680c5fc577f12a75b4c970b102b4389dc5b6a1f4de32189cc83e6bc14d73eeb3ca1a89cbf54b270711b4a67f7f213bc1dc6b2e1976e6d9438ad50bb7dbc815d39b947a22da24a599d4b4ffdc2855470da19247dbb1e6c0ce666e2e14196efd13ba14e11028e74ae8ee585b85590e72d0e6bb81fb80cf3984eaf2d4fef3009677afe13504a1b50c3af23056daacab811d4f07bc1af0ac09afe9f1977888751ac02bfed109ef1638e8aba1a76afbcb1d4fb32da4ca6529aee916683d99ce6cea2dd32faccc3b29c77cdb47bd4cb1f0ea0589a5fd436d4a3ba92789846997c639f469d3199cdca4de275c589c1ee951c7de93172f88c066f3bcede88bb34633a8000000000000007949f886b857897e7387b683955e1cb673643ff838c10fbc0f263ade34b096db1c7f000075b14be06fe89800d1187669bf96dfdcd0081cf43cde25a1e97fd9a69d4800077ffb80001cda01d67e1c8de19cdcba22d4f09a30077fca7fae3b441d1bde3393dc30d2829cdcb12547f050359cf7e306de490634db0eb9ef97449c19c52220028ce7beb38ab06b70e545f031d5304800ad00eb71cc9d0fff409ffbf03cdab2a7511f96d31d680973fc8077806f300a91cd1f0f64e3a9de9906a33f1b79908f788849000090004348b32ef3c2684888019feed1010109f996e662201471bbc000ec0000018a1dddfc0114a01f7bbde14c3b78018990021fe0009c000c9000029f100edddf0a266f04444c02b88989031988eaf2afc2a83ffac19a8111240053ffafc17888a083167075de86f05b444c12a80000312ff91e651cd97ea57a05a10c1aacd1cc47b33dc7a611e9000000ec21630d0ec65d2d17447f1f5e5c3b4c0782bc64ca01ae60385b04167ffc403bd7801201ed4019eab2c70f11d00408f872fd86acfff88077af00dc03dc0138d47a63c229d20741dd08a1ca08cf486e84f8580768000056004611fd6e1ca81518366a5 (by decide +kernel)
theorem h13_46 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_46 := growS level14 (certifyS [(152,0xcba8976543210),(84,0xcba9876453210),(0xc6958432a170,0x6b1540c9823a7)] 1 b13_46_0)
abbrev t13_47 : Nat := 0x391009d0043102e102e1822043c03c118420b400b4007901c20
abbrev c13_47 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_47 hosts14
def b13_47_0 := c13_47 84 0x40b164e61bc3d1750e48635faee17591660e2498389b5d64c57ec072eb8258286e58799cdfb806147d0f45cb40b1d1f62f0a6689e4f89728d0aca352e7f20c18cc2cd682c1c752b09de9dc452cb63cc257d3090c0c131bab09e25d700307f7adb1f83fd83921693b7a03cb0cd5946759ad29838e91c85680e5180f076602881480290f3808342ce05da03120138c47700df015982f51caba6c1cc0e93088431499b4cc4b21a24124a60a04323814104af1c4438c833948aa30452688459199b08161048249 0x3fffc43ffbc2bedf2005fffff1a71c54b022cd7ddfc3ab0edff69b908aecef80000183e80001c47ffffe7c180001ce2c17bd23b00524ea96dd112aa1ed763b87f06cc023155167959999b9e066b636b10cd53236bf9039a7be4ac37a4fee8ef683ffe296c8800e70c000000400000756e7522204fd82a9dd8747fb897abeb9ccc6cebbf428b3cf3c800000000000001d6fbf0018bf24dc0ea87491eef778f0b3bddd3f844feb84b0ee5565a6785bde46757121046bc99f769dc1ff7fd67ea0020775800027ffff8801de13fffc02a00000eacee562832bb130e6e8d46bd1a45686dc9a22541c0f0f43afb11c1acfc6271b4d396175ac64518ead050347fefb4003beb7a2d8a90d621b59c2b8f84de28f0777ffe847ffb8b3ffe80017b80048e64a4d1ed526dbea1e5aa58bf35b0475c3c95675034f9e6c30eff0e8ca14abb364cf777f1de5e22e534e67807ff100fef101e70c8dad1cf04b017708829888805345547aaab00b3dddd40c44458148001003165e067998705b00000063fdb5e0010521104a200000c40000149812b317ff64bf5dd2d58a23a000ddb3fec00417003211c22b4000001dfff0005e1d2bed742387780080f6c47a08b10cd2f7cbf88bff4bd4c1f80019679682b0000e95a57a60f70006d995a0ae1c75bb83f01b0421ee14dc105b87db78024800021ce19d80dcb3d6990ec41e1f9e20d531f3c3114ef00b10edace04f0ee434980eaa4 (by decide +kernel)
theorem h13_47 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_47 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310)] 1 b13_47_0)
abbrev t13_48 : Nat := 0xa58110500c31027083a043c142403c0118111810ac007000e18
abbrev c13_48 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_48 hosts14
def b13_48_0 := c13_48 120 0x6c0fd1b03be8fddab09bfc64dab296e8ebb58abf83e0af58d7b3a324efce03f06f0fc1a301cd0f8b3630a78faed24d59a033876457a5daf4c45da573068c281ae42b3b9ebe2f2dd7e52bebd034e76115cd02c5c4b896159dea60d929805e06146e166bbf52583cd81f95659493b7f12e700184dad51ad5cb69b148f151151e441bc11042d3421748618f10e5f500e43d0bf840130b80192982cad4256b789eeec296304c22d072409f05224841e4509cd03aa05542a9cb7386e52f090e821494290a41509221604aa09501ad885c8431284c52c025a1ee521427084a5890b013d7fca13612241d294c50a40360c0f00913d6678ccb5811160e681ec408a065220241ee030880908d22194132a225285288c4316b019 0x1000000000000003aa2689cafc2ef0873dd9763503d10f7939b104b06e84446dcef7c801215803c2075e775d20346f81d8f35b8e3146d6cb7b9e5e6468f98de1be1ce61dbd01c4e77e4eab6a1fd003825e1c6b0f6068bdff071cfe5294a3ba3caee7789af4e2d24391c73d442cb73463b91bdcf7502add0dcf43cc631d921d7faab1d49f1d29fa14e6d8eaeea7ff781421ea7511580087ebde167319c3fc35fe1e2073455ba87f2485334f247357d8c8018e0750bd7408251bda6735aa683e25b92f4e35c427de9164c5ce6f9076f900a9f653bf753367f1092dc9d494480bfefdfbcdb92df87600197fe752002002603f57a9dc9fbffc2f7851138a650070448ab070ef398ad06f83ff8b0f7a346441ee46a211e796832417a05f24ebe5837d749e47ec7511948847c8c4573ab58b96cbdca9e4dffc5ecca7c868f0e7c3bfa8401800c7dde202ae004006de8dee11100152368ddf56220dbc0d279ac51fde1ffe9a1bfef38000000d006fa3cfafd79ce7ca5dcc3f8000012c000005afffef0000970ffcceee096269998ccc2783fe7bbbbc29c222220d44567bbbbc288000003114feaadde0a20888259911ca222215e6edf5ddde14c7fffd7bde14c440000cdcccf21991057197c788884b50000062032ecfdde0a643bc23bc4416527035f8c86a5ffdfddf8022a00e11a9ef01507e1c01df61e853c2bf1503d40af02be0a59863ec3d0a605a985bf4ad0a6afc540cc3bfc271dfa172082dc8a2fc845dff01e80fd0112109412e110d9b0ecbdf4ca1c91dcd081dc0e05f439fc7e830dc5226380efb767203737d060623d8425000402bb9c98534242b6877f1f20c3500000003bb3c54e8735b9a9a34450e00efb0f42955f8a81a9a57615be1421f013004409c29318c370d506c01e80003e6fa00a504684bdc8f3c351ffd200011ee1aa40cfd61498908bfffc02d11ac6e2e11f63e681fc8ae950c859f (by decide +kernel)
theorem h13_48 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_48 := growS level14 (certifyS [(67,0xcba9876534210)] 1 b13_48_0)
abbrev t13_49 : Nat := 0x24d014701c310320c38043c1c3003c103c1118218800e081c30
abbrev c13_49 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_49 hosts14
def b13_49_0 := c13_49 169 0x5c190959c763faab1753225549b10378952e2993fd3c61417cd83913baaacf3796507cc50369654176976d135d4dcd85338540c04d69f353f5a8f51344077a1596073d439984ad7567d3cf5137567970f044b3f440d6fdc952c14576cc260c5390378034dac5806553f888502efe614914f48ac567e0976c8f3d216d853505ff7dcd839460e35553077505b70c94b15f91c5839c7567d9cc9ceb614da17fe125f91c9839c861279d7537261423d596df565be8ee22935ec24c9d3c55285d852755ae6c0f512e5fb3acf04545d91256b9af612b697644c5617916cabc6127f1596f73bef256d31a3f220501de0314164f48a95fb3a8f50dd612bbd16614420179123f31f4d887543032a1301cbc10394cc8d68f06850417dee04c7f8c2b7009370842147c40482111e0e1c3e082a505a03240a580490f340222307861b0e325830087d02bc41b8834134932f245680ac8955329a45dc82b116e02a645ac0b1916a0ac455a81b3115226ea45161e843413f54221a2515192831f068a00e72016dc1f70355066da25504840502e9c18a8b9642a88c5288a1316162a26d 0xd3c602a006b77847954e147b3cc86031dcbbfd0c48c0cb483c922e550ca40fd039a00e9fffd3fede71000000003bfff0e3da13b778e78a253bffa00ef256f5e51d4a5776f75b02221cc170b49f4c750f03c94ac0a4f449fcc39c20455ddfa002a1d40000fffffffec3883144dfdb1f3facee9ae14dbffe32b0e6000000ffffffff3baca3d5c807b9aa9d47047ffff8af059ce862ab14cf74968eb3eaaa21e0e2529c4eff07fffec108da811d4f0c0f7f49c5767271cfcd3966f23ffffe4000424e23d768ee923e9137c1ed71185c1d235d009bfffe7ff9d39834803ffffa811b6c87fbf80357f9add81fa5aa304d9af6cb4cd4f4b97d0eb9537d14b413a13785bef5ffe25344de886a887def0280e7d004000730ff0379a3bb95d2cacd3595c0468b5254435d27f82e97b3686953603f4dbd3239be338eb876c5c990eb0167fe3ffff7f4e743fbb709383f113be0a92e4e0115135fed0b5612e900699fff7701579fe36803fbf7ffc40beef4b97abc89351c5c66dd305bdb924ea00807dfff7818425427b9016900da3db63d00e01edce65e9ca2f5e08459c7fbf7f800480ba23d5dc1441d4d379b4564c94bc31e710000000167fff1bffbf7f800480ba6fe0101a28fee63bff7eff0009017443bbce2c8293a6f0013fda40023f8e2dbd3245b2e14537ca5e66308b83de9d4fc3ffb016837c9cd5d2fbf8e881b49cce1dde333ddd4938ed6c7495842aee711edebf212014ce732140dedfeb206310ec870b77590d0f3a3797aa211e2689e51374e4e0a4271af4682da87d3f546f34e2a35c7ccb91bed35e299c0df04da512d21fe41b011cf603408681e71858e6522ecf695b42c6751187ebd68da65d8f3e2b9447ff9930d6852b586e80d171c65a82a430795634dbf4df30007db35b95eb80d0b72e692b4863c1f88b00e21ba3cc1973c733a80a8fbff5bc0698a5616d4a38d8acf24ed8f290f0530d61b1270eeccfab8e64b8df7aa142602bb8200000d65f77c00012d5722108804ffef8000043520bace000a32f098c80027a220000d48b17bbde12c000000cf677f888084f0000016954366666429a7bbf246670ae080000351510c001100b20000003510000062a2215bb56016445401480000031ddd600be668f7999f8572888003321feccef0053da1fe2a21e15c000000cc40000189ffe64cef0511511053ff7bc178440d85c3ab37979cbec21576b823e969fe86e277e8d0760e22c341fbfede15441f8c10b10228995c206f00265783d007625805f9845bfffc26843b0bf09fb8bd443777568520460f94fa3ca1d8359b0b6cf43206a730d8563c00ff87e28a11140006e0fc47000042650084c803b0027ddef6c1b95370201da80d215bd65429be32981ab3efc2fc115c84044370f05270dceeac80cdffa0006b288d608771ef13f0e472fc4bca24fe101790117004eff8d806a802602200a0023808804e0e47168ca3 (by decide +kernel)
theorem h13_49 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_49 := growS level14 (certifyS [(84,0xcba9876453210),(96,0xcba9870543216)] 1 b13_49_0)
abbrev t13_50 : Nat := 0x259010701c310260c38043c142403c1118211820ac00e181c20
abbrev c13_50 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_50 hosts14
def b13_50_0 := c13_50 240 0x613fa159bed614ab96cabc613e5d59c085658ed7535a5666d96b13640d3915826a614058ac46c5bf84584b1e4ff4f18060c40dec1036c060d91d6b9a63bef04f045455e77cefbc93baaccd667929e989034ea36005d6d28a3f44e558066614e8183a0260dcc89e09c5db0f8acc1f5c5ec9034e12a00517abb240bcdd037b35016b17069c3baad16b9c23baaad79a9c406d24d1d473603bd4e6a347ee6984b2140bce9162c76128bd8345f2b0e5184e004b7da95917c769bc1cffb07220563a2bfc5dae69d5937d3b88a52df8556093cc36b9458b89750a33cd2d52e73856099cee7db5d42998364a6136bd4b6523f450901b4c5da8c959a076147d176cf86143412e2435fb4a0f4e534078495a7e4877cbb52230a69e6bd9ea80b8e4c9ea295b8eb834daea6eac22bab094707f5711b0794566021599ee563292f123a9981e20e866891b125dbb8891b1a0b84e829f6a085ae3ad0b8ea8e20f91b01ca660e44a872cac1f25a82fb4c096f10239bc5772415ba640c83c86bb9c0c37f180682a3985605c4870842b1214e11281e0e1c3e082a405101241a5c31b0e321e70184440a0113086d06bff1092703f8073c0a7899642c8a6950dc21a243409491ab1295ec6d404b8093219a42610b80df8b0ac1c6da98944a9886d10c835386228c6f08de05d04ac814d0ae5218a633096e0ae425885a11a4134c329c44a09c4a9491390f420ea4a98d519405a44b41888179874316860d4c2a5815b8aa52d4a8f7291c60dd66c222a5194836866103221784272818512224215042922d0d4a50b425682bd 0x80023ffbe3bf80717fddc1d41c42907341601bdbee417acf366908a485bd998e6c024bff1bffd40e6fe0d33dc0fa3d8e70826df12f07289c6575dc654a0889077007f000ffff7036a4b06cfff35131cee60e17ddce2a0773b963bbe346dfd321d4d0004102fafb34989784efe54f8f9d77ffb10f07d7f01ccd4012d24ad5f8077aab7b4b4d4d4221ddb4bebbcd6fb4b0eadac115425aa006d48be657a551f787301694a406b80718f2e6cb3785e8a2ba3bdb92221dc003083981be40023fffd4df4438882b8003d1c7d2da215a99a82cebbea71406ffb0837d40e901fb1e19071bcbdbf82358c44e3227bb58c669a7a75204032d1fffbda7363a295c14554cd3a83f6a1aa7c225e71d064ac42c302cb3a8e10001ffe71fe3985b47cab6279a439b091d04a43a910de20004ffdfdfb1a5ebf2ef20014706fff10005fff80036f622342201eca47195fc051887a0936dcc76339444419b4c089283911abc6f2c594ae1a143e6b307f6a0db910a53a8c0680d64c61f38efffd3f802800081c4002c07fd7fff81cfffa7f0050001038f8038286dff7e8714bd40fb22f43c9bd841d47e23827cda1b2c3fca41d40d70304a9d248e50d7c285aef4bb2266dfffffe006900036940013febf7eccff81de4f262124379b14f91c5522efcee42e452bbdd39c6d326eff23fe05fb3aeaef0885e803d90ee379e96ce8c41437baf44e781f8831eea00108ff2705398074b7013070c81d4fbb86a66759433881a3caccc2b5e9b670005ff8f9fa3481ada1f1da721d9d65ad3328545eb18eab4c77036fffda37a8670e2e201056710566835efb89693ab4b15fd8568ead879043f1143ffb5c1bde85fff0000c106f618abc06fff4307333fc82419364ba737e7ffff100100e7316cec7eb909274e2651efcead220fb3b88f61a8b1f0e466798de2f69a1e5164e39a9ee5ca8014d9c7132fac97173dbcebbfffb000780053781aa6ac2d2a8773980001ffe01df807157a27de0e3f8b41dc0134efd8a30006f4301fc28074eb8e23957659cdc554ce6fed7ab39d8a669c50dfff7bff04fd1cc15adfbbbaa220dafa2c8107157c837caa3369650ebc471664b9355e6ab30e3fc010e80003c737ac000bff3f5f469a3eefa00606473682b37ca0bfd3a0dfbff42feed005d03b883077757ef3a41d405a007afffbfd1cf7b088677ff6286fe6f38efa11ca48730510b98c3e05523ad601b89a5f9e7cde9ed925e68ae59378b23fef60dd410712756df691159a36d86fcfd310e595b667be000012d022000008affdccded09664260a400000188770003120004200000a5667f770004f24420062a23fd9e001466619988004f66733341e822240b443bef0004288a88803143bab37422a00000000137ddfde1fe414c0001088aaf212210af24000000096460000000144000000cf7ff800000288007b37b425c437c000025dccd1324330afc00008000278a19765de68596ef0107718531150052000000c7775802f088a803399a3e665de15c453f2667782c80007544441480000031f7dde0bc11104bffdebdef0961ae3727468d2fafe7e00008ef1f3783565fffc01ed3400000416000ea54267b841e512210de37f19c1cfb02e44d1177c5ea70eda08d0ace041c0cdc5b570ce389673588a0001000e7fff8006ac2d30d0e79fe75e1cae3b15c391562129600deee30292d76170082000047ba1db70e5136d0c1ce82ca0313f0fc0bd35b6c187bf4000001fe8f1f3039c3c040bc43be6c0ecd99645608b36a43d076a30f3570874f17ad0e595e8100ed7ff805bbc41001b987fe70611589c03f0edcc6415010d0003806b307bf6c04580002361b97e07380036b706930e5442f3f87a0edc7cc10400f9f10c903b03bf3c0de2a66d4a88bef0c0a70006fe9f0278001b1f09660dd0017fafdec5622e68ed986e05c49a1bdff6a01980a0029c013ca4f721ab63681c3909fdef0dfffe00ac008b684754390086f78730efd02d2647c43e11c37f69c1cc16002940130000000de0e8522aca4 (by decide +kernel)
def b13_50_1 := c13_50 4 0xb589bb0946ab5ce0ad95ae 0x571c9fba94465f0eb80000000000006753a7cdf858f77c61de5a7c0d96b35428140 (by decide +kernel)
theorem h13_50 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_50 := growS level14 (certifyS [(67,0xcba9876534210)] 1 (merge b13_50_0 b13_50_1))
abbrev t13_51 : Nat := 0x30d010701c310321c30043c043c03c103c110c218c00e081c30
abbrev c13_51 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_51 hosts14
def b13_51_0 := c13_51 165 0xbb4ff2b3922a5b01b0a118acfa79ea1cc7a72f30732ea82ed2eda267a2e9a06d2ca0f98a2c0127a72db0a670aca10b09f32a0e4722d128782259e02e6acf2e1ea26ea818e2ed48881a581b0728bb6479b0176aa7e4aaa4d8a5c53206f12acddca52688c27d322d0f2c1ce3b0a1307a89a2ed984c2922993a78c293ab0a132bb521b00788c2844b0a142c29a82b3f04b698d13330cc29b42b3ecebfd9c9934c664e759e9c1abb4fd9ea25cb68409e08a87f5563007787a86e9e02f6b68402b395894de7ada0dc94dda306e00c01d494ffbcc032aa06f0081a5430902cace54b09f5c8da93249e44b8e8db007767f3e9a29e9889d5d8fd4543aa1c8c66d44fb93891e680e5e081ca66476af81b3f20bef70263fc04c1c131c7a1681e861b832102620c44783870fd00b8036202a4051013406481493412382c027861b0e321e7008500888c1a61b2544ca8b845b2824566826b12522cbc514cb0db05660aad141c2100669d060f940d188a15943a2954508db2d0688ac155c1f70355066da25504840501e983a383154b2c85543ca85b48aa81d5 0xceb23aee573cc7679f83d25407fa7980f22754ff9a73e0e0757d3352e6ef1e790f200e9fffb5ff5e6d0b6f38c906f4c2d8e6d357f2c4e53bb9c7b9769cc9e40eefdfe57fffe1ec9c40625f659999fb3891cdc1707197350eefff800000001437bf141dffff6ae0719442604039e7b33abf96026253e05cdf78578ffa8b503379a45aa488a1b0fcef38fc3796233a80753ce25b7445fb39bdb084aa443858b388b3c752efbcc8cf4ca0f2b44a0d2379ffffffffffff6711de93a916ef10d0f20f4f5900ff97a13bc9129cb8d4a492398ed052c0289b0a4ef00000000efffd37a90ef63f71260271a01b9cefcb006c9dc000000000000003cc0023ffffdff3c7140000001a3ffece2a9de4d22298dca3bac241c055bfe254ee567d928a81dd8d6ffffffd0000001c6d6c137795f1146f56008b2025e820e276c6d20123aa12757eef1000fcb8e9bdffc166579ea0038e00bd334cc2c06717fffffffffffe9bca5e5a7fb749ed1ce222d9de641d9b38ceee9310cdf1329d630e49dec2002b38b3c6f0c0d3ff3cdf7fffcf88480031c60011ffffeff9e38d97a48049b6541b54c76a4b999eb938c020b2cf4fd404df0008fffff7fcf1c5ffdcbfff000b86fffbf7a61a85809bc055a25fa7c16e449e1bbac3d726f2ffe74000a087f9de800c5fffafbc04eb160754dda49f1a6ba5e4ac898d826fc6319b88d00c310f2807d9560159a33ed59ced5372e3671043d728c3afcc297ff867fe5819a5774e06a91713e01eca03e368531dc2c775ce0a0d96019a1bcfd2ef050bffb0da01bcc0ca13f380e75ce8a061b819a1c4bc29caa0c2c9b8eb0bfda8bff0ff4d7eeee00157a879a6fff0e000f8218dd08b78f4baf94da8f2cf676e89d337e7823889eedc46712b025ccbaeb3933ac48b40825ed72071cedd2fdf684a381dce8723205eef0a1ce8b4cab44199a6389cb64b8fb06315aee1ffec000096ab891044027fffc000021dd01000008e8877bbc001440000018cbc12220009e888000350e37780022a000000d43433443c028800000b40000018aa1933354135bde24442c14cce67002200570433c01a98802115111101100b2a2215bb560164454014cdeb005e1500470000057bbac01784454019ccd1ce21ef0ae511000661feccdde84d1003226064343fbbabb42c8a888295111053abbbc178a888831100000621beff38afe32fbe017d9c21fbc7fab808f01794cadc1bfe1ce9c397bdfe8333c6e91a1ed1b431c1dbff1e150419ce3622422ae793cb84160a6053000000077edc29efc4558c4232c00ec0118013786e018731e4c1a1b8b7387439a45dc61a987de8761159a6b04fc4706b7216b4ced38d115c84044370f05270dceeac80cdffa0006b288d6887616214e1b84f82203905821aa611f78028007a4c180c7a23923cda41dfb5e22de115004c0c6922b0a4 (by decide +kernel)
theorem h13_51 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_51 := growS level14 (certifyS [(84,0xcba9876453210),(118,0xcba9867543210),(128,0xcba9076543218)] 1 b13_51_0)
abbrev t13_52 : Nat := 0x70c004710c310331033043c0c3803c003c010c318800f080f08
abbrev c13_52 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_52 hosts14
def b13_52_0 := c13_52 93 0x40789184b2b40d3b18318a612b695973061432d02f3a2b1bd18485240d4f57e4a740d270acd4860bac50349b60db698507a40bba501b4b6141ecd80a160e6c9585c95674cd5393756738984b2240b1857ed2061447184ad160c61d0159960e80d5861a2ad77983181560d058372a55f63d83a0035a8a48026f1d51a464633038fbcba2d42bd3508851620111882130419880df80220706067834105830c3d190e1256846c18e8109433224241cc81284e5401b19862b0866588ca3584632856544ca85942368e351a4b1c95712c0f43104630411f881a18746168cc1 0x225e8c001644589e7d3ffffffffec14a73a0fbfd900281073abc0600877f045c0ef67f9802101072a1e71fffc3fffd90349fffffffff60a539b8c1145046aea51d459a57d44345060ebfffffffffc00f37ff77eb88005031abfd8003ffae40e79525e21fc3d17fa1deba5a41fc009da63c8e1d2f41708c4ea793000000000cff13ac00000000000000ef43800077fea479c6c0003e3fc0a2d6772ca238619b488a0f24003fffcd1c00075654f6eb724c3181de90000efff6a03493d621cee25b0e3980337a4c7fd8195e9f990b66e25f388d0000efff2803589666e598eaeb35f7fcc85b3703e9b4019bd263fec0cb5da6646a14d3a0e7cd1ffbc00614e275ed3433ccf7787d0f29472c3c77ffb57cf7802787fffd7fc9c564c854efdf87643ca6cdeabc881e270ef48000efffb501a6cb80ff810f4a09cc8ffff0fff6c034eadabbc7b79e55ceec7fff0fffb581a48113d235e1951cbc879c00001166990000047088800000053388dde00822207fe680055ffd005378443cccb82b8680003130000522000fde000a6aa330cd0882b800000318000001a88a84477000594f0000620000843ffeade000aa891111775685d4f02cbd36e32ee7f60ae108fc03c0a400170d87d881ee000dee4f029a000efffff7ff88ee793f4461244b141144471c22e1683e042967fd80072c815950e484c55743fa52c9070ff08ab706bfda802dba0f45c622f6383581d8002e903fe201ffdfff00d7fc06013c47e744236801b40132bffe201e8e01e00d7683d717c8aa6150c99f (by decide +kernel)
theorem h13_52 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_52 := growS level14 (certifyS [(84,0xcba9876453210),(16,0xcba9876543201),(152,0xcba8976543210),(163,0xcb3987654a210)] 1 b13_52_0)
abbrev t13_53 : Nat := 0x145050c08c3003f1832043c143803c003c00ac01a8007001600
abbrev c13_53 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_53 hosts14
def b13_53_0 := c13_53 42 0x3e777902688c0349300d047e89f8f8cc8d406ac0c781c101480243cd1878949101b0016008d0d381b68044468b001c18e2314802d0b3415e1305010d06b0892319480481c110d20904a1b88358c52058508f8211 0x17ad0acf8030690e30898215d231632cf77ffc8002580001c4a99fca6f286af93ca2a509ef10bd3c9d412863d2de00741dec88400000028840000000029df000000000ae42000000001644caf3bbbc14c8777fb78882ca4ea8a3135c4bfa96ed50e5c4a6ab8112f7c3882f281d3ee1ebd9c210023d0263dbffc1be0ee000d400410f86076ffe93487be221aec1fde8f16cc11770fe85b6ff9af0e7eb83a005e5a1bdb8e31707ed0f040c54be73437768801073c07b83fc45000023fc01e021e829a52c5449d331f60730000460568e6aca3 (by decide +kernel)
theorem h13_53 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_53 := growS level14 (certifyS [(84,0xcba9876453210)] 1 b13_53_0)
abbrev t13_54 : Nat := 0x8d8110701c3003f0c381424142403c0130013000ac00e000e00
abbrev c13_54 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_54 hosts14
def b13_54_0 := c13_54 13 0x300d94a1263c0c44888610e1e40140a7803f0842044440ec09f 0x4525d15ba3b32b4afb1dc2211000a7bc8f77bc002bae8379999a157f7778400cc2ca53320251e74bff5d7ab8445e7c0381aa000dcef3100d7f7ff05ba63a85604b891a6a3 (by decide +kernel)
theorem h13_54 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_54 := growS level14 (certifyS [(118,0xcba9867543210),(67,0xcba9876534210),(16,0xcba9876543201),(0xcab8524130,0xa8c9b76210543)] 1 b13_54_0)
abbrev t13_55 : Nat := 0x199014500c3003f182214240c3803c0124012400a8007001e00
abbrev c13_55 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_55 hosts14
def b13_55_0 := c13_55 19 0x300bc0c036435c78f0343277117182810ce621a507388654802515c416843f0242084418f881d 0x1fffe000012c000e245a1dfda98287323fd5e3b9a57012c7e5f44ca37800028d85290de9034befb480b0e4b4f80af81ff886b3b0ac83500782300007c036c3fc3f1f213c1111fdcc1f1c0affff0000117f87d00008a00004604e72a8ca3 (by decide +kernel)
theorem h13_55 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_55 := growS level14 (certifyS [(67,0xcba9876534210),(0xba8721,0xcab9786543120),(0xa8b7c650,0x6789abc043215)] 1 b13_55_0)
abbrev t13_56 : Nat := 0x20e014500c31031083a043c0c3803c003c011c1188015000e08
abbrev c13_56 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_56 hosts14
def b13_56_0 := c13_56 103 0x40c623062747f3ea30075a3fcb89f9da04c495d2ec18d2b16d05d60c5417504c612055fc8d0243e0e23ab09598c24fd8e30f8c189c8c6772b655a0e2594b35c4a52c2e4081c879fe01a148b5651cc8752e2df5d91110349c5da749769ed612b5166c7c6142397fb3411f8897642952d7a5850755f91c984aee47f0f072992612b9577256420821080741f4d8474322038fb08bb9c02f610042f22087600278a0efc84c38d07580fb20120f1f10e80e84c46ee54cbbc232383c8053482cd0652086592ca20b4480281e541b70785865c0092382230496086e12cc34584172c16514c22584ca08a45128a2944b1895210cd20d8411a8331 0x147787c01175788cf26fafbfb34707023bbfff3ff43c000cdeffffffffd00001c402739e47918aa63c87cb7da00782581d4f81ba212c98349cc9f351d905913d388447381be80700df3d6316bb3af3f675abdeb306c58df07395d16fd98742c6b3edbde3f3012fce28f7ac6453ff7cccf78b9692d1b7d669c7fffff809600006ff469ef2bf02999bcc5b563fc81f0fd3cbebea29108113b6799a323c359ed21c1deff0ff900001f038a7436c52ed2b10deb1f12ada259ae1c756976c330b4604ea149eb5ffdf1006d1c152ec33dccff3aac7ff03ecdd03b4eefffd0004b000037cb24638797ee8853d8e9e6c969441fb73d9fffff603c0000716e640124f7f4a29de0b9fbb854572f99ecf86fa5b0ef79138a0663cc196cdf0dfb1cadfa1349b06758d504fd20b034527bba05bebfe3a0c3525fa413ff96cd724d883f99083537ffa77bb85008835db7fffffff74335892000136822f4dec3ffd7ffbc164a2e1a7d4596b21cc8887fa01a1b8e6f777800021e4726be4c6b459c533c2e32f100000096f7777783dbba00022213ffde000010c3ba44200014ca911199a12e0006600612e8088908784f207f5d777053dde065e0613c43f3373024caaff003310ae8890258444016c0000019ddecd001110ae00000001055322bbaae0abe21f999a1c164022200000016c3dde0065e816cc000018a7af97d728a97400210c3b4fc0d5a61ffc3424a716978d08e55018b0106e2cf14cc479402ae43b0f10970df8773806bbc4501780003ff601d5022025ac9094370624d3bb11cb0ed2d0ecf11230cea40f441cb7da005f8066057ff4988c3d0a9b2261e8002f4d92f6077a278de8c45000009d60e8c343f0023bc4a201bffae36e3114260cb2e8a4 (by decide +kernel)
theorem h13_56 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_56 := growS level14 (certifyS [(84,0xcba9876453210),(0xba8721,0xcab9786543120)] 1 b13_56_0)
abbrev t13_57 : Nat := 0x20e010d00c310310832043c043c03c003c018c018c015000e00
abbrev c13_57 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_57 hosts14
def b13_57_0 := c13_57 25 0x1850975da7d9836fc6143a17725e470315327078190f3480203dc802930107628aef63ebb957a86384c150a255446a881f108121e9741131 0x4ffffffb1e1e0038bf17811e17da634eeb3a1fb8c8188733bdbd9369e0c369ccbdcbc40000025f796ef80005110d2210000a2222af3bbbc167775431111057147eeef009300000067fbad4444402b9bf77800419b28fc445e05b30000000000b317b845a8db65d00407c7bfc437c47002f030dc7f0802ff3d9e9bc22a0000001dffbed30d502f08e414902aca4 (by decide +kernel)
theorem h13_57 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_57 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(118,0xcba9867543210),(0xcb9810,0xbca8976543201),(0xb9c85342,0x89abc76325410)] 1 b13_57_0)
abbrev t13_58 : Nat := 0x20f034502c31c30083a043c0c3803c103c111c0188015001c30
abbrev c13_58 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_58 hosts14
def b13_58_0 := c13_58 76 0x10378340de3d4b8a6613e7546c1440de31847245db23cf50e640bc1171ffd3d216cf37455d4d6976ce060c4e5034ab52e3dd034b660b9ecf50dd614cc902f013273ad015635d913184ad45d413184816612bbd8481752c21d7532461424174aab40b0a58508f60c5517bc455dc9580e51526e5c820fc090891f0422345c07dc039201283ad871c021e1863c1e402b245384a383eb22c345829ac34c86d91c183926114932d45509ae09b129465228a071416288c5 0x7916e6fc4ec014da000000021bffe0e784f0410dc500a4e652e97f7cfffe581e7c9172eb46f6d9c775e8c1d2ef1f9ac8f2468b4353905400e68077f4c1a3e958e6ce52e979ad0984c8f9faf90c40933c8deb34bd82310aceeee6849f99760669e782b7ea910160aceb834b3d04ffc7a81e54b5b27b8948491cc15133298ca1daceb5eaa185d9adb9a47a16de61f1d249cc8420a00563be2c77ea1615e23281e9bc0078ffffefc034c498960010a8835ced9da80ebd5d0dff007ffcbdefff37aa40f5240affd2c797ffffe807807f9bf3e3dd6f121ff8cea9ce0d46d6d203a753f89b87fec03a4e24dbbf441b2e13c3b848d42ab7780e7a7940adf1a05ffb3273729978a9584e1e67b010d9e025a337ad3eca3908fccdfbf071a12c20e86698d74f2f802800fd07fc9c450be5e476c9611778000003399788000005359626af3826d8bbf154320ae180000351510bcd0000b2100000354446f76fc02ae66882217f85900000062000000667f93dde012481fff5ddc14c0000018bfffbbabbc29fbbbc0ccbd02d800000314f5f2fb25232e9080c07e849a3e9b3c3bf4bc6d8222800000238496875e043b6cb10f8c2287304f86e90078561cfd7a03d10020d1611c000c8a33f3207ffad26e0445a83f1a80fff8708a908bb3e4641b8000287808fc4c3ce0e77e6179ac8a550c8419f (by decide +kernel)
theorem h13_58 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_58 := growS level14 (certifyS [(84,0xcba9876453210),(144,0xcba0876543219),(0xba8721,0xcab9786543120)] 1 b13_58_0)
abbrev t13_59 : Nat := 0x215010d00c3102a0832043c043c03c111c00ac018c207041c20
abbrev c13_59 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_59 hosts14
def b13_59_0 := c13_59 75 0x308ee4c1b24b09ff8bc1f32ed3b6bf4c0b0a104c0ec8b0a5d8c1c7e30734ac1cf6b06e04ff2784ffd5da791836ea5da78d79d3f61212d8150f5db13584fe261421584ff961435984fe1613e45850eb60d96d836646143418477160e7d9752fe5da930818f660dd287ff585dc9855ce8656d4d9608b449144105f5a415b607db381f4e90754710a98f01f50f0904600e4d0032dd40f4de0038c41304783a80d181243cca069135225a15a42cc845926c247c4aa48371091a36543ca81fd 0x1d4480702407bc00f3b8f4cad5163e9a3bbebe3ec001c0154ee878077d7800879c40000013700000388a0f934b08ef25a3de3cb5ff44dc933591739541bb6968399a3229897a81edcef15e3fff5ede6c6dce30ac44f33366b073b324cadaaeba7bffb028568dec1b3a88fe6de032105eb3d8ffffff700000039d25a97fbd9621a9d4076e41fffb601a3ce57656b29a06d0ceeadc49d1bc63bffa7daff681c8b34fc0cf241cdfffffcfe20e637c861a2edb8f31e4779887b7f700f1ccfffccd0243f301ce1fde021f5efa21cd052d661877f4b38fcb0332e69ff069a3c7e804f621bd3a88bd08e74cf91a7145a3da6be43f9ce2d65127e2c0e718755cc2bc221aa6e63a88f1a8ebda451c8ee2675c172072f183befaccaba419459a79fcd702d0008311be7b1aba55db8961cfddeb5718a518238b60f6b4e6097fb5cf777bc02184400019fe680000419c43e22011d51dddbd009a4400854e88808004f11888033fef80000430d20fef000a21ff7700004d0feeecc0092ef1111100278ad5eeef0490cb7fb33482a8888a0039399fe043dc15cc65d9d99a416c022a00cc200000ce668df10ef057304908f1c2597ec8839d07a00003e0107000f7f10476afed1e88293ca7be1fa0eee1fe114f43bb100475bfc8c21ea901fc007f2d4b54944579915ce0ffa5477b83f3d5ac50964b950c8419e (by decide +kernel)
theorem h13_59 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_59 := growS level14 (certifyS [(118,0xcba9867543210),(0xcb9843,0xbca8976534210),(0xa4c180,0x1b490765a32c8),(0xb9c85210,0x89abc76243501)] 2 b13_59_0)
abbrev t13_60 : Nat := 0x24d070c08c318320833043c143003c003c018821882070c1500
abbrev c13_60 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_60 hosts14
def b13_60_0 := c13_60 115 0x300d20c282f2ed52abf3c83057d0c284d3068e6b8ff92e4074ba995bf85c0556d02ef940bbf102c713d214cefb793f45458513c60e751717b75601e1834585c810d806995ff8457537c6004bd84aeb5ff839764925c8109717b84056a5034fc3fabc974af161161d0354d61384901e3440bd2901b5b3c10057069960195184df73c114984ae85b5689254c61995b85cceb153a5c0e3f70e1bdc1b9a626895824dc118a56b741866e10f318822304e198d33461ea0240d2b2419f0014160e0cbc8335aaa2365f79883d22cd81992322944c2cd6518062c02642cc45982b21964d24925912820d04c26910110f213040e08541287221cb61837080a11e638ca61930724954c0ea039503205e450c8239 0x56d66deeb5e87038fa75e12f2063fa0a9e68000000002c981ce92bb49b6ffe7253cbdba6228a158564ef5e3068a0702f239e5c67fb817438a81cf3008fd17e7f034eba13805d04dfa71ca5d5f1be98bac3a80028824df7f9974662e1b3f1a919ce0000000000000077800000000000001dc4c6bbb89fafb8dacfeffe97e10021c53d6294e8642686ff68a792f3192f47373df7f3ac612847360d269bbc326fa733d6b2b790eb980e29d3a240001c226dfffffffffffe01bd89380f00790ce9cfca52e604eef0a0ea73adbc36c97b4c9e48000000003bb81ce730fd1ff40cca0ebb84c3ddbc7ba26d15bcf1b75ed1f9be1b2e646a1d6649cd00b4ffafffff038c6287ac58851774ef429fdf0e0026ce3bb400000000598839e8e9a05f9ff4cf6792cbf40bfffff4d2417fffffffda80e76d000f810f4a09c480990ef0026a59cd9bc43ff52ea5fda661bc00cb346b3796c4988ae2c6bcc063f4ef0f80d22e7b873c3c6a48e70a2040fdcf21f13b8a003bfffffefe71713b1da8a86cd33ab5cd0bb33925dfaeff44c4440239797877780510000006377780044027886b0880005129ef000082000000c465b5dbde12f0777878808570800001abcfc2200009e17fdf00004d2f30ff0eee0b30d0000670000461ffcebc000a624000a7feeff08110571000003399a1c865e015cbbe7bc40248000003140000062311da9ecf0a65765e914c372fd4771186fc7084748036270c706791378fb84593879c8022fbf0e4484177880833f7c416bc22b6cc789d44900bebf87248e0f33023f22570b775b082fc2203ec1eff2884fbffd201bf1e11f90f605fc277ff8201adb8ae30e115ad94006a98177c1bb004ff06e13eaf00e60002001ce6ce230d7f7108c010027360a706208f679a42380000006e98c07803da5d81dc1e8ffed4039ebfc866422fff900b4cb20520ef49bb9c1cf30f04e0568e6aca3 (by decide +kernel)
theorem h13_60 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_60 := growS level14 (certifyS [(84,0xcba9876453210),(177,0xc1a98765432b0),(50,0xcba9876542310)] 1 b13_60_0)
abbrev t13_61 : Nat := 0x24e014500c31031083a043c1c3003c003c01181188015000e08
abbrev c13_61 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_61 hosts14
def b13_61_0 := c13_61 72 0xc28473095dca5ae72cd8f8c03282da084fe0f296177f23c240aaf8bd9ae25639044344813c7f062a0cf9f5d2ec612b951fc3c6127ed769b747df81a4e31f7e0c4e92e2df5d911180685614169772564201647d3611d67b474322038fb0821d803c7c43a01f131132a1e386195cd3858844609651200a836e0f0c009a2c3059453089412a822914a90a9eb10ca0b841b08d43a0a0ec804826513be0b44528814b9004fc11881e5 0x100094fff6ffeb0e2e73cbd0c3cfd333b93b8e144f4fbb30eed6ff35769607ab9e66cc2bd5a4cb9c13c9bd01859661f0a8ef4872c91f7cf57c8f7c76207c9fe6fc6d15cea21ac0aa236c011c22cc3f3ffcee9bbafcb37ffa681e6985a43c6533c1a3cf060c08f9ff3f839ff70090c336938de8225dec1e006b33ba67117a910bf6a6790fef00fffef010e3866b8ef26e74b93b9fffff60f000007171166728f5fa001ddef4515f2d3cb7cea67ea3ca6cd73821e6cd75154ccb27783ca27d2f7c84b81d0ee77e146ed8aa9c1cf6df20c15ee3120a753ffffec05a0000736767c8a7e29f0467b7bb76ffb1ee74c3aafedb4f2d24144dd669fdddde12eee80008884ffef0000043100000621dd2210000a7665888ccd0a77139ecc666164000000020aa6457755c155de76719988573540fe99dd0b3b40405988c2b871854a7e7dcbebf7a91876098e1c3f127780f778c47d7c6d403be1dce01aef91405e1881ea2223e846314396fb400bf00cc0ada9072307b3ffc3c03dde74bd1e22cf1bd3e0f7a7ca641c8b06b383948f2f7873b2b0061bd200dc01123057833ea7809e022c0000001db4feb8c395a37df0df800cc00981977d54e49950c8419e (by decide +kernel)
theorem h13_61 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_61 := growS level14 (certifyS [(84,0xcba9876453210),(0xba8721,0xcab9786543120)] 1 b13_61_0)
abbrev t13_62 : Nat := 0x259014500c31026083a043c1c2003c1118011800a8007001c20
abbrev c13_62 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_62 hosts14
def b13_62_0 := c13_62 20 0x479fe1060e4c430e31e0eda041088b0f030a61cc83d8809200a098444081df804a0a860308661 0x23a950ae1fd039f0bfccbc400000298222af1199a174443f021de30ba9efa22b1bfa5d1625319f04bff5e001ae601906e88effe0000e77104a86be027f46813801df05e0276ed1d143ffe2969f622a0078019968d4a19fc3d4980f608c32e50a4 (by decide +kernel)
theorem h13_62 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_62 := growS level14 (certifyS [(67,0xcba9876534210),(96,0xcba9870543216),(0xba8721,0xcab9786543120)] 1 b13_62_0)
abbrev t13_63 : Nat := 0xa98114500c31027083a14240c3803c0114511450a9807000e18
abbrev c13_63 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_63 hosts14
def b13_63_0 := c13_63 86 0x6141f961fd860ff0985179612c7176b1e5c7525851c139a2157f2e45fed9d68476612c7566c6a60fdc576b27614709851715ff9016842558e5e583fc15c1a25851ca5c8085848445f927d035d13876217dc1c60a2b966bc86109258429a4c95412f11c0391182fe7c226b41d64024404828161c62205531920142c2158608f84098423027c8068181290b145c8828a15ab3712c6898c565f8cb2d565bac37196e92e6189d311e62349601a84e148ca4584138887148e24194432c071066a50d423a8165 0x169c3ae5ad88ec207b8905d23d11119a73e9ca615a051a083aea1519fc455bc21d40409ff5c4001be77ee0172e89ffd1873202dac96002a86bcf7e4e769fe70f8f279f62143a19fd9c417ffffffffe008eb1627dc9e653819c403f1dd0a3e3f00eada9c3ab6775a01c65df5a66cd976f0ea1633775bcab6263b8081136c80006f1d469059bc2773439cefe0000001190038901ffffffee70039fbc5922ee930eb0ee2f4b6876b49ba14f6ffaa55b0000201c58019c529010010ea2dc71fb871ede23be094075000a926954989956678e711dc003ba5c0005a672d36b4f1c532c1bcffee783dfc82c9cddc464882cd2b743cb918ba064fc653f9f51d6a4c013edde4eac2a48778013d94e785fd22ff3ee433de683fbbdbe12d954c6644214c4567bbbbc28809fece77805900002308000033c00009c40000ac81fb75ddc14c220000cfffef7f0004f08000033210005210000066b332f050cc2ba000003100000537ffac4000279000003100000168c47ef33c029ffff6ff800512000006321000066d386c56c4572f9e43f8c1de1611e86ebd8efe87773f7840445077f0521c01df527053c00b853f765a88ffb701900458931748a093ffffffc1fd67118ae117b0e8f8e88a9f91e17eef9f0b73f8c818c03781580f3fc861783bf8292b3a58a1e8d2d889708e163e1f9823aade1120f7d97ff0208a0ca78e84a3 (by decide +kernel)
theorem h13_63 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_63 := growS level14 (certifyS [(194,0x2ba9876543c10),(180,0xc4a98765b3210),(67,0xcba9876534210)] 2 b13_63_0)
abbrev t13_64 : Nat := 0x1b0014c00c3003f1803140c0c30124012400a800a8007000700
abbrev c13_64 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_64 hosts14
def b13_64_0 := c13_64 7 0xc034a078186c34802050440e805f 0x14a39306f966780dbe890c70000051b096909b2ea97c3c2ffb0012f788b8437fe30006204699aaca3 (by decide +kernel)
theorem h13_64 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_64 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(0xa8b7c6,0x6789abc543210),(0xba873120,0xcab9786541032),(0xcb765342,0xbca9867325410)] 2 b13_64_0)
abbrev t13_65 : Nat := 0x398014500c31027182214240c3803c0104710470a9807180e18
abbrev c13_65 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_65 hosts14
def b13_65_0 := c13_65 194 0x18517c614735803ef6145d1014a740d77d851c5614349034ec22d66d0159a313604fe80a6145fcac74260c255752775d4244e04025fd6e96ea225f2bf92032f605420c50594b695ce040b5cdba984b204b890176b2740b189706a25fcb892e9873b9f6d84b1f5c0f25851c460c25cc9a49601b1d851d040d3b5469713baacd02f373cdded7c27b605f84fc8b72b1949012c152dcb1736f240d751850d16032149009846e0c9848475dac7176b1e51a5bd035dc3d3cd902c613cd28d752794ba76183fc55bb3e96ece85c1a1d76a296128b5034e95ce72d2daa85bb40d84a2f58194984a3540d3a98429d2b379c99c5c60ff11739c26109308b5b651b12980f0d405664f4e3b601b2184a383d391102f3a5d4d8502c5f605f811b84d5ba8a97069951b0bd02e4740d384f4e43603d78feae25da8c97536a29e98984a304a3714ac74556b535257074226e10873040f4990872e3de388f5f441e1ea07435c3c58cc714d63b5ad02a4a22400b40e4493255c49e17f23eb6494ccd0f935c93bc02088a4c38c4409c631cc648040b0c11f982b084430cd505a90b027c8068181aa63e426894f9058d4ae065894c8298552c494c8ad921326260e6c129835964328945988a39146a64a4b319cfe790984138906920ca0ba4172887990ca21b449e9d19297254e489a86ad 0x8ffc49e2f033e68799d210013105cc23ac788792b7fff4ce4eeb37595585081e41f772ce31a2b5077d1d5ddb5a25493682e2a224a53ab739e8eaeedad12a49b76a5519f3ba39d63c8700000002d000398b4d75839a2cf07131feffecf1e000733a7c6867096f32a4c472aaff620c8ee4cd934400a98953b8e72579801be4ce2a7b23d2e99d9a4e77e8c9da1a3c0ea6eb687e8a8594a9e6b8b6912a3a760da26ffdc7c7cea0ce666109de0cab6037fe5b92c44bb700dfdd9cce72ab7781c7f49480836bc66e3cb811fed2c001de715a99ae9cc6a5c51dc7b8b39392611348807ff7fff7f8071f8ed06946c8109be1b5e2d47de3ccb8b513edeb48d6a75b346cd67bdfe46b32e4ca6107ff19c4f700969fff5138ec6a5f90fca99a39f4ad03781aadb1b7358cb340cc6546ff0d0f287bcf246b797874a9086e32ef205e17d8194cde95f8002e8309f1c78e86b52086f30e547db537468aa71dc6334eaf442d33a874395f22a1c4871fc4dc82900e78369b272391bf018c39a94f7370d93371b5f44c99b5fc0406f642e62ffe380c203f6ffcc04240d6cac52c43fffd33e7f0717592530cf8c0fc7554ed706d9826769e0d1e63e67d98961d2e26b9826769e0d1e6344e9a4251f6f036eead98b6b68c58dea075fa587f859a4f4937435ba8744ea61bb9d37349386deee2e1144a2f1a1dfde819bfffba60db3aa45bbd80751a7a42e37c738418daf18d16a5fffe659e3e23d63e182ce3e15e1109fffc655b6f44a172a6a03af632d87c6d1d3439c58127ef703b51b43004facbcf3134e647db29e101f9b7b07c87ffed381ac704dfb20fd08d388a126ddefe5133599d3f6c0829e458efba9b4e441ac486df48c9850fcac90e303bd73fb61a4ac75816014000209d368ff0fe1fff71e039e818cb13cb165e710cc3af8873f740e392a335bc52fa06d263397561adcb23a961cccb7f4a13e0ee42f11f087269b58f67ba0642d0000537bffffffffffff4df078c1412eccd137ee6000000011fdc79a69e97ea6476f33a90b2d16b36e04c711adaa1161b7fe4e396f795b3887d137f2f80c060265d34ee348553b3fc4006da47c676977d4773ae77d7fe8197c24de09a8ed2c800138e6fb2b8969bff064752db09dfb1b48614f24c5eb5320d32e37d9d22556a7e659b6a3d9ba1a83858db5706919a5c1e837a74866647c125d39c797864d9f106939901126ef9edd9943f700acbb3be46f79f06f002569036accaf1734b55dc713430dccb3ca246bd9ceaa75c7ca35bff7800080474c3fbb380268000d888000319bdffe0dd65f87f0084f1320052eece0066244200677eaf7bc02388000019861bb757c135dfaab32904f10da98ccd0a3bb999835888ce0072a4200a5211005a227f5bdde14400000189ff756f8049207fffff7053ffffe0000015c220000cfffeffe8004f110005300000066222000c56665e0a198572dbf0062241005600000035bff79b7e013c000c83fffb8cc402d900000310000016981309dfe074bffd9f98c3dedfc201af08727f0f799b0786afeb1b7788758fdb5f8863fdb401bd60b0006e62a5b20223f7c4ecc0219ff30bbe21a000752fd00ae31804a8001d63f61c8730003704e385680036000b929004e7e92dae60978400879006c701f85a3fa213e02f0959647a21c8002efdecc9877c7ba4035c010232f34c32a11f3bde5f108a82cbca1b9d2eb7439ff9c0441e8076028f88e0acf8704a3 (by decide +kernel)
theorem h13_65 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_65 := growS level14 (certifyS [(67,0xcba9876534210),(0xba8721,0xcab9786543120)] 1 b13_65_0)
abbrev t13_66 : Nat := 0x254010d00c3102b0832043c142803c011810ac0188207040e10
abbrev c13_66 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_66 hosts14
def b13_66_0 := c13_66 214 0x1d9110c281b3d75e0492184fe36143406f97a61384984ad55d90c97fe465d90bd6e45e1be57d851a8612b49706a25fe29871b6d61161c45f206140c1850d62bdf5ebef1b0260dba581d880e04097e3d07bcb39994308a74ac1a10e593c4010a30963cc0befae6270c1a151e3638c1a38adc8f0b98a92ffbeaba7d5305cc22a71b1e2ac4c1cd3306e70b9b708e039cc1cf6add9e2b9ccf3071e8c24258c67a8c189d2e4084bb5263093be8b171302a1e400920ff19ebe417190186ac03d3e79e0e69d7fd565f2c1dfd2f06ca2c23fe0701cec27eb93ccd2c1a15b095a8b8ba7aec924409a12ffc8ac18542e3f0cba548aea15837cbcae6df6c26e13060c4ba97f30626ec15d02e5d04789492f960cbb4c0aed5f4c15d12ee4c4ae73e2b5a989081ca267208bb05a2e0a03e9d18ea8e23198d8c23527387a0b2314337c71d854e32cea1cda5034f160ca8442e00b8aec181531e8504c60f91b01c85c0c36c817586054e2826182172bd05b1ea02c1e184f904ae829b8095410ca3307a2448e210429a410bac1e9c63f5373b752fe3d796814c434984b04d449680a9094990d58122524465a90940d320a7124e149a29b40b4c168869315341a4c34c168e850b921da5234a419ac826a86928927104f23a247348b29a3421264a44a5a10dc240743648781303219552949419247209d455283a1288a499433283390ada28e450e925508ba193430c81fd 0x1e837e01bd80284e20000000000000075a80000000001400f29f001109fffb003b8c0283047793ccfdd99cbefdc436275eadf27c6cb9a1ce33a844f7e815791c407ff7c0b04f1e38cd552d094e083271872e8cccb903961dc93caeb2ec85dae77b1c0163e667d19be9e51840f5faee6faed758f93f39836a2514e0d818906946f8bfc87f80ac8f2d44a295fce2151c7110ef00b92ea66f06bb2b6ce1d58473d459d4c7c576b0e34513dcb1c4ca69c4237be3f0fb0c9af7f800807b052d1cd5ea4432f472c3d1eff000000fff80cbca7f7f9a255c86dca75256d6baa736cc22c6a4506a54df69b9e26aee5894e74d9170ea29e71e9e71fc30b01f01bd388734f1485d8f1d9d6453bc7dac34f80ea99eae5c8877d237aa4ccd02d327b6716a035efc027bc93ac0bff160cb341e71d1d5a9d526c6dd1dd03fffffbffb03483721c8f70fc879d7ffaa005ffffd038bbc6ac7ba4016671a2d314a3dfc2d49ddc0e34168c10c4e77080dc13787797dc1e85f381b718c079c0040bed106fa1f25960e7b9f273f1b5b86f7048c33ae2c7d7e93efaf1b79104201e2e0d838f1c2152307eff07181bfe00142bc28e38e1dfadc56b1fc75168c676c569e2b27bbbdcca9b9aecc229b11f615dfc49c4a5e806d7afdc70eb9228abef24f6bc757fe80000013fff40040000000dbfffffc0000000d7a41b775b77b1cc3bb01a9da30478e692e07805e77ffa6bd3edff4cc25ecd3ea084fc6c1b541c45dec0e0ff2b0676d04c345a035289ddab6c88f7ac2214ea606b775ece5bc8e718a1810001f0107528b4f34e05da0d2b4d2d32d2ad4d37ab03d78b861c19460fda66aff399ad6d80008002829afffffff8000001ad54fb0012e84634f38686e1eb02199d7d958227df8a667513bb2ace1c994e36d70a38ec674c9c713007010cf6f9af1bd5fcaec2594da6db747fa22d1c6d827c4cbcebdf58e3c301755d967f44e6691a5201e0f1cf3ba045fb0021dea539aa1200405be241879081a496780bfd58f2138c4c359ffe26dafc4d1a39199836ac3d4355c1cc0e39c500edfd13d1319eff88fff607995355aa355d2a2cda72848fd2fddb7378e39018f6a2770df1cb64fd1b4361a5c9be1e3157a75b8cf777bc021fff7800041fc22422011e859fdbbc12ffff33400248c0011a7c44322209ffdf000008776f77c00239008000041917e7ff804bddf005202210067ff76eab4238a18210400e840000199000029fe0000bc4400018bbf11201009ffadf000087ffffe000097331d10400278ce277c002580000158000029dc4441fde13c53f666b3828877c4cc8cc29800000199066664c84911110520000200000164448d01888800031753378466415c08d00000002c87700000000591200000000a2006403fdbc16437a2c2fc5065f2e0c95f843a7fd07e0fde4496c420aa51cabe1170b083c43fda7101873a9639ba1f9029f2e1da5294480f426b8c64847309dd53e2297fdfff87ff8847dc3dd092ed873c60388076814bf083d0dcc42e0fdbd6f9087a1de1e01b9fddc15f18e3881d8004029189a3821e9a2f3f0d50f02f037000843e5c00c80456ed3570622d0b5e219fffffe007ea7bef581fa50b15f0f629600e688ac0c3fa21fd39e12f0f65fe81483c1e58390d3cc870fc00400a1cda5f18121142de1a507bfc0c0380450427881ad3d4d819ea6b4c19b0660a907effffa00e790ac5d07bd5777c80450a21b500ff386f9c808a0ff82f83d01db96de307b966cfe1bd09b09608f8786a03800021a15e58072e9c90867b713db48458d1ef0872f0b87b43df8615ec622e2dbf0039000000073d87bc98a45950c8419e (by decide +kernel)
theorem h13_66 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_66 := growS level14 (certifyS [(0xb8534210,0xc8a9b76325401),(0xca974120,0xabc7896513042)] 1 b13_66_0)
abbrev t13_67 : Nat := 0x255010d00c3102a0832043c142803c111800ac0188207041c20
abbrev c13_67 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_67 hosts14
def b13_67_0 := c13_67 240 0x150568c1b2cb0a068973b42067e8c1c7ab03b10c23ba2ec934b9ccf30012cbfeb8306ca6c23b9206818c030f1f6f40be9bf2fd890b9b70b975d9ae912df7f2b3064e370e60e7d8accbb279998fb7b23875011afc240781984a4a7bcbc18c32e6280b1c67205dfcc24fe24036a81a4b3068e2be582a53144c2526b06ca4c1b1c205e68c1cf6a53ac26f527a36f56ff17852ec612c90feaf261292d7fd675d90c98453c56099d76c4d613d497e3cf3c6c0982dd14069ad830b24006ad84f51613cdd84f5860d98901b1660c2a982dda4006f501a7440b969034093f85fd8054740d3f0feaac40b97102e596128c984d7040068902e576147d1750ac40ae0584a483ebc58e50675d8e1d2dd486128c1034e7612b4d8308f60b75d0340e4069c502e3f40dab9001bc40d3998309740dd4d001aa5dc8415cae65806915b4dc49064523c854950fd053f6410ba4573180a79502569e2838a04d06207c7f422542039340395f303884c8f0022316dc85b32214e6811e040210f80403400c6d483cea244a601104821b9ec00b582bb920829340b6b88842d202a6b01b0431efa05d61030db44778801b93a1e0f24264828c090dcbd0879c05120334124a44bd5756bee76dceb9909281b4036a849a49245abd4cc44ca6190622286d04ca8990ca6096426980d1053289522484c9289348961328271170a44a41ccd1312342886412f4c0651e8294839582ca0c84446c5c1918a12362d0c4850f0b1116224d16111321584926926505ca1984562c135803b06c609c89218833846520cc8950d2a0ad60ca8239203a0a7430c81bd 0x30e49167f9997c4e6c0cc7c92a9f306d3fafa3a5560706b60790e8196fe979dc59ecfb7f49f0cbf4834bd203d2937db76853ec650613cba12f98234cce37517eb03d003483bb8f50e35ca7e271d5f084f4542414538ffffffff000000df39b577481c939a775a0086fe0919afa0e8ed3fe41eb0ea54d7c2ae0516653b9fa065ff9f60a6398477aac8358cb81d7fa5f81e05ffa675780a7e97fe621bc0effd2c03ffccbbed33ff0d00b7fd2fbe202ffd33fe200798005781b7eb120992753670eacd30dd91650ae87582817ffd7fe68d317afd000500331c4bf3e9bc1842ce6fe9ebc4574b4f1a3a82076007d8282cde191f617128db98e685ad08aa0d09c73b87d31257b7fd4a39807ff780877ff87181de2fdce28232b886757df4c64e71fffaafe50500328bf5d6fbd51395cef789400044024c6cbd7d1d9cd20c37a252cde2616df43997817b49081ffe8efb7c744a477fe04e64215fffdbebde0e7fbffffc1fe0046d6695d40fce602e73c25355a7ba712b3a8d07ffdd60f061fffe0000000001bfd4de0008a7a41ace29ea11d7a0df1cce10bbdc425b3e38a7d9ed14af14de4ee533cdbd033edcf3bb0b11ea46d2cdb8ef12d01f2b0ac5037dda5fada9ea7607138a0c2e5b436d71dc055a958a4e67a9ccd476305f7c950da2b60ae8ae26a051e5a8c9d4d0ba5aa38f44eeea9910fb0de61435c198011ece70b37ccb847f49a5ef2a1db65b72b1cf068f8d306ff934929940e4febf6871c1a3e2201bfe4d2cfd337fbcc0187823005d007f79ac7333542beeed86f75c15c51d0d12e3ab3fc4bfeb540beebd8460851559a502fc00bfb4f0ca6ae7d82bad360d72bbc9131dd68c3794436b0a6297435cefc53bf2ed04cfb88379b6729ab37827bc787cbc801b72395c73dc6d7738fbccc70317c670dfa155da64abe4937e570184a33a6d8717ec2ffff21e8e6b1135fcce81b498e2f5681fff780f9a49d1c8896792d438b30156249bbee039c1edbe513af26e399c08243458f77e2793ff0ffeed110ef4f2000009ff40000379fffff6000000039c039e140005fc271437443fb073544e2782ff309f01671c411cf28ff22ee138eff897fc6b8174020e299a8188cb0305fffcffca1a5f6dbd8ab75268db37c2cb47ffe1847c0e8001a7a7a6f5cbd1d2a4c7951bf9c6b12520947348ab21486477ac3586d414e3de7882713c5b2d2183be2d33cbcdf0086100005711100067b7377c0023c8884019bf3c000021a43fbbbe0134000014feffeee0009eefccccc4027a7e6ef8004977e7788004b00f0f000820edd006624600a65e21990004f67777bc1ea222000d6d0000883f0ffef80004b321fbdccf0a220008440000188000029000002ba201e221e13c7ff773c002880002110000033fbdbdde2413e220000cc44333bf3c2880002130000063fbffffc1f8bbeef12320ae08000035dbb7e000013c000000010e4400000012d0ffffde000ab7bc00000002b90877fff60059bdffe0bc20020ae222a00cdf77f803799a1fe63dc15c0000018944444199fed77780490ffffe7800532baad0e5f6197e7a431d620ac7803887e1bbc4443d80c882af8920001dec1fd2c3ff0d503c3fac3fdf17a8c3b132d88c0fcb47fb0008abdf1f8710652523b07b0f56a283de003800734e3e3c03d400002bdfd4b1a1e80002182250c0dc5f5aa18e0000019b28eb0039456574d622f521c5a07edd86621be5f7e6304102a00ae011d002acf3bfc3c45acbdb943b160a150883a7ac8d0e406fc0adba19e81cb718b7687ef4ce9435ab6ca01aff3ea10d57d8d9e1cef109b0d5d316b1288ae77040876bf09580e4310a9387b39d5b41bc0000001da9cce798419421cb7a22f3c030c39000000073483eab43d65902543b938d20e0fe7c03981ca009f117d50d68730786b6483ac3445401366f9ef43be31ff30dee75aa18b9694e0390ce1100211fff6a018b4eeeae0f77979106a03fdc01b87677f06e02084761eee21b8ff2805edd0fef0e7d3b07d1a47950c8419e (by decide +kernel)
def b13_67_1 := c13_67 18 0x1af3ef5bd665dd84f5d613d0dfacf0a4007f5052ffbecbb4c09fc442bd5be30a050ed57fe4e52af08022fa06960 0x2113ffddea0c0bfcf7e0fd006cdfdf233beff0010bfffff539ff0fee1f600a31cc0c0bf3f3ff34719fa4675813ff636a448262f3057588eecf3686ccc721733bd33a67731808d8df2acfc65844db01c7f17f313be826d73c851905bd15307839d4ca6ff42fc9335ed2e9f86729d54398cc1b88a1857b74796c6ce2d5e9adf48f2d233fffffcfdc1c4a39405cab27618d40 (by decide +kernel)
theorem h13_67 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_67 := growS level14 (certifyS [(0xa3b190,0xc13087654a2b9)] 1 (merge b13_67_0 b13_67_1))
abbrev t13_68 : Nat := 0x70c014510c310331832043c0c3803c003c010c31882070c0e08
abbrev c13_68 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_68 hosts14
def b13_68_0 := c13_68 84 0x30a1a4c1b74b06310c1b9d309650c286db095b4c289e252c34c242825c5cac2895b06272c283d30a128c18a525c5c4c1757b09640bff22b095aec2844aafa7ec18c3bf95ca5875836f35fedb559c8f5651551fc3c612bad84ad160dce574adf4a594159ce06142298509a61213d2e936612ba15833f6143692e33355f635850d144d5cc75472038fe0130dc047f3c074a20a1522420cc7065c0cf400a0d0416081c1861f5aaa24bff51883cd30ab294e52d8849189c29204a15645348a590cd295a413c81790cea1cb430c823d 0x55ebfc17e01370e77c46f1948413b78e2eca2481deef7bb3bd509addac23e8063debffffffff3d40de8803d040203d433bd924c1b4678bba8ef95fdcc215f3fa6def37f4fb73b57b8f232ba23379ca4c6d7b51773216d651bd94ae2245d5b5ccea12d8cd76c271333bff87e1f0b41608714650251fb203681de180e0005fd3e113c88a2d72e8348614eefd00096ffc2d337857a26d97fc4bb9d61d29633c2dd079cfffffffc4000000ea9ec0003c006420e75fb00f79701b541e4e4f978b7a493067701010067eff0c27e7ffffff00000e7dc51cabe3008f275cc8007018fb0279dd2e262533d6e2d9ccc47abb89efbb8da7ffffd81a40000e6a9a2386695561ce668bae04c8bfae14f71be4449fde42dc3bdd48438f8866588ef6efaad220023c23bc3fffc003fffffcef084b4301df07f93bf3da667e907c041d4882a8d6fff0971cdb59481e547c8c6fc78290b55f438d3a101ff022615f3793ffffffff6fc039feffff1000ef135ed6bc7778026cc4ee3e2fb81b9370bede6861a111084f0ef190000053115aeeeef0a27fd5dde012640043bc0014cf6f80000885784c3bbbfb82a88800031bbddbbc0f10b309882510000063f00005600008400001487ffd3bc00155271540457725fe38423a401b92c71a6622ce35c0b4410005ec4f007008a1c3fc003d92bd3c0dcf070d8b712c618c7238470fcdc630fc02942708240520000001bdffca00d6788185b8440bbc3d81c637de8920000001bf28f04e0588e6aca3 (by decide +kernel)
theorem h13_68 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_68 := growS level14 (certifyS [(84,0xcba9876453210),(163,0xcb3987654a210),(193,0x1ba98765432c0),(0xca97863120,0xabc7698541032)] 1 b13_68_0)
abbrev t13_69 : Nat := 0xf030500c3083a083a043c043c03c103c113c018c017001c30
abbrev c13_69 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_69 hosts14
def b13_69_0 := c13_69 96 0x306dd83ff19306dd6c1b830ffe4aa4e4cacd96415422ac3f9ea5b1caed3ec97448a5cf7281a55aea116c173caea0aac173d8fed341586830a142c1b818e30f897010b0902cc2843055fbabb5162ed3b6974562ea6b49011fb0a13281a572ed3fc900f7306df6c1b8230a0fc5665f2ea6480e513b0a130ba82ea036263aa1e0d6f9a2ea028d74f05086503e9b44749411e98a06ce201a2a803a37076f7e0a85380e512018b444488a8311328b23861b0e341d603ee010c03180724024adb389e063c1c980c00588e0209a0b14506c2d494e22b0d303a2436c8e087c10bc30724ab0946502ea15a48b2c559 0x3898005800870001e4cc8b74778b339ac00000000000000ea00003ad3e00000e7f60cdf0014e7c71e477f87bd0088beb8fa616c889ef0295ce62a509eae0665ace74a11ec273f2ef59e50f4bffbf231a6c3cbffffff4780000dfffffffffc22000756fff0010f7b3910f3c400000bfe1ff47506877071432be4e28c4f68000dc8237c56dbb8ef0965d4eec5800007f23d9a4a573f1aeb1a9538b7000001fce9669a66290fe48f7551df8af60a4fb74834fec3f40b006be11d47cb9be3fb85a01cd9b63208822771ceb6d8000083250cd67fffffd8000001c7bb44dfe1b2b450ea7fffffdb480001c57e7b0bde56c27c7761770810eed11a0f38be711a1e917f69e6effff5dfd480c6f96e0000df10886b3c9004c5b73bc36883c5c1a5db7be713b710a4dffc53827b5dbab921be26828f3588ff9d9013da9c4d5aed18fea9b9ac2528c70ab82f4da4fffffc5738041c688f46c633949313c96a0af55f9957359cf8b45dba57fe6ee88ee5f7804d12000063fbb73781fffee1100109e08918835a23777d9a13de0408d0440018888802913fc7777c42a844333377029880002911000526669d555502ba22244ccd70590892103311000062f042f487bc2b885fff4cee8591511052889025844401699dde05ea2220a5111105a000000667f93dde012442fefebbbb0bb1116057bbba817888b0291110eceeea0b21635e8ed2de5d00607e4ffa8a0ec22946c884774b7c7bc2286b346baa25e42f8290acfe10dd9f800ad6f27b0373cf04f03b0dbd640720f30fcd823800c429d7c5f003b08ea400dc000005bdd4bac41f8256cb186a5 (by decide +kernel)
theorem h13_69 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_69 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(84,0xcba9876453210),(0xba978621,0xcab7698543120)] 1 b13_69_0)
abbrev t13_70 : Nat := 0x3b030500c3083a083a043c043c13c013c013c008c217041c00
abbrev c13_70 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_70 hosts14
def b13_70_0 := c13_70 66 0x183a024ee3257ed1f2e736166cb2560cfd83738587f3d850d359b1849e64e56186183a1160e6c549c9960dcc8accf4394305836ea2b329901afb1995b8599c421333803bd00281e101ee40148068019422a3c1e0028311181283ac879a01120139026e09cf0358024446990b721ea431eba64c1741be437d86db0cf61af01a4234a46102e245841b08c61984234c61948729 0xb434ffffffbfc35a935bcc9d8241e4efba83fffffd7c9a45aa40763081510eb43fda59ddee800e790c7fffffeff1a78d8028d043cff43c8d61ccc1d786de4794827ec0f8f759e1df885160daa39b771ed7977839400fc48ea26dffffff8fe33b76474007bdc08de009974ddb3036c3b8517ffffffdfb35c22e8b380bb8d2cee55f20fffda8187edf809bb9c46cc77afeaf11000001133e80000000000000079bacd7399e70a02ddc000000cc150babeee0ab3237d504882b80000019a000000d442e3fffc028c000001980114444001a9cf77800414430dbbbb00b2000000c6222800cffff80000805799a37a43be15ffff82700000033012221ff7666805dfddbbbe0fc430108800003100140529eb9dfb51465d0001bfddc036022af25d91e115a00c8905f81aa25877f84e9401ddd3012f0054383c41e047ffad8063e76025df7290bc0fce1495680081dfe0ee0b41a74d250472c00c001eb43f4401da5004000f6216cb0e8a4 (by decide +kernel)
theorem h13_70 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_70 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(84,0xcba9876453210),(67,0xcba9876534210)] 2 b13_70_0)
abbrev t13_71 : Nat := 0x4b030500c3083a083a043c143403c103c1138008c217041c30
abbrev c13_71 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_71 hosts14
def b13_71_0 := c13_71 127 0xac178b073b890112306e089b5f3306e0ec18aa2ec8989dc64b095a4ba9ad2ed91ec18a5b0a48ab36592ea648a4e4cb06dd8a5b0f30959eb3630b07384c189d306272c18a8a03bc69dc3c2e9556c1ceea06956c1b71aea11631a4d2b0b8e3fcb5305cf6c1b8330739ac1ce0a06f06c257630a67cc1b81b06dd2c1cdcb07364c28342ed9c0c2568b06292c1b7f3073a6b0fe7a971eec2574a93ee2c1b7eb0a67081a572403a6c1cea30a0d2bb4e03095d4c28331026168fe1e306dd6bb508a0361ac1b7daea0bc9097e24482c2c4648ba1da0fa6d0196ea036628041aa0a7207051128629b8263c1c908d111842a44541888c09e187434d075a01120124064ab08c612cc25194aa8bd216a4a74c4e1290c50ce215d432ec45d04fa56ac002d103a303cc27084cd01ba919493291454ad2057423ec559 0x2ac05643a463c1e8f7f26f377104989c9e7591a8f92d77e61cfe9fe27b87d9fc0778862e20caf962c73400149ffec000073a658c22c8399fc9dd054b2ab2fcd30b947f451751acb0ef9c4946cd9aa389c4e2071cb0e3f166f17d246080e04719dd2b7ecae3a6cb438a8dbda5ed3505e679cb90cda3871031bd85992b0f4a9998ea000000000000001e4564320a0021bc4ea1ad1c19bcf4429c5df92abbc0735da3cd90499d0edb56e71e3fb61659e7a5f3a800000000000001d7ed24d9b8bb2f138d2941feded34035801227ff1bfee071f39dac680585b3fc1784c16ff50e37ec6791047fd01c76039bfeff4fab9cc00000000000000ebe7f31ef909c994e67fffd7ff880001c4a678dc8370d2cda6b31846fb1e5a9c4bfbf143cafc4438b7900f6ff468f939be4b9e5e57815e7144a2159eeb85236844000108fda49b402ffffdfcfc0238e1120001b889aecefc000ffffe1ff06d13e8f7ad6f3f91bc7782dba2485c88ea8688888703c3d0e7773ffb92023493790943825d75bef39d57df2a401dcb00efd80e6b1dfd3ebe75416e9e001619936f66bddde221ac339a078ffdfffe60239d1fa00e5bbfc967134a2146ae9ad6ce2edf0cd33b33fd37a44370c80abd09b5d02f807f5b8b7b9eeffffff94b0000389582686d0b6619a3dffb85af7e4dc034ee1b8000e07467f1c5d5fffe3e4690238a79cb953b46a019d6b03fff639c3526f1ffffee03c00007391ae6c7ca2ca6ce20c15a59e3d475275484fc7becc3f430f30a3ab9bfd3d04d79719691ef14a14e724d86e84d061df7589090833420bbbdce0a3ffffb40023fff43343209f746f37b3827d13fffb40029980021517888a66415c3473f777c2887ffde242136000000cd4442aae6382cc888815eeeee05e00444508148004001988800031fffe00002015e668ddddde057512042a2220a41fffe0cc04a88880313047d81d01e97dfca00acb817f481b0be8500df8e71a10ec000805aeafffe01fc000dc0ef4f039f920d30f11e25f9be1cf802e2fe4cb4107f98704708b6e7b8e3c23b73077a08eafdf901da0001193ad4019cfeac80d41e447ad4470fef100dc00fbf0bb30dda0064d0ed2ff01587ab35f00a1f8256d906aa5 (by decide +kernel)
theorem h13_71 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_71 := growS level14 (certifyS [(152,0xcba8976543210),(84,0xcba9876453210),(0xb3c270,0x23a980654bc17)] 1 b13_71_0)
abbrev t13_72 : Nat := 0x5d034500c3083a083a043c1c2003c113801380188207041c20
abbrev c13_72 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_72 hosts14
def b13_72_0 := c13_72 136 0x18392b40db9d830985d2b895861a5d9209852006147d17ec48612935fa2eafb20c1c881ea2385ce6c1c9fc0ba4f7ab0c2e9dbeb3068bec25193068a09dc64b07240c1c9d292dce80accaea6b4fd278457260af5ce50d35db0f902e5c565ca901d4140db9101d4960c2bd66cb25614950159a40def1037bf40788901d434ee1e18393220056501e2435a89ce50ca3cbbc4d83c440bcd15861835867d66bbf567be06340a4daf9966bda40786d789205dbc715cb0156d3055bbd14467345d1230a78e423f1607c8d80e4d00e1eec0cb902bc3dc2d5210b54c01105a20f480029c00f071a2f48160828211037048879b0e341d70185350e425d8427886a12c42dec4388941308c090b1b12a605284ad60fe8414882a46939b961232a011003cb007d9009600b12c46508c6188730a8435484b9584a9894b1286a5494b4054842c03d992a923424ec68d 0xc3de6dde81220d33d9b97b37ba027524ee47de04b0fd1e7a1e41bcefe3ff80d2ceb722ad29a8c222a751c92000164412a8f24443ffbbffffbc3beef000fa000128de00000015ffffe8e6f2400012cdc40c75612fcf14f0f8438f2d40da1877734fe3bf651c8903945eb4eeaf9de0225e04f378003fffffc00000ee1965da07ad32b01e58d4e60f09762ca77688237d8f9f85e737fffe800078001be373648696207a477f8bc0e71f2f9a36ca54e3aabbe06b1d5ffffa0002d0001ced219de2fff05fdd8c62a29893b073190739de2d45b0732abff01381080d393444a3b7e21f47518106ff9f0de7073b30ef3f183c9841dcffff87fffb0001ccffb9dd882162f4774100005efff3f273480dffcb5f8726738db8ce07b250963ad19fc41a526543cee8e9ca211de04f1c469d35a6fd887033caaa7e919ac7d08de3fffdc001e0000e600179ffefc0006d887b864ceb4a213af00000141dffecdf03407bfcffcf9a7a41b7c1c4c2346fdc34b39b43c7c9bcfc21653bbbf5438807bc158888158711e2a42b67764c9c7b76e1204b8366e10f3b40bffff6a02fdeff7028088031e4a2d1d900bd31c0e000ffff13f0718d6fff7edb8ae9bd6f0fa88123f981cc3bffdfc601a06740002bffe20000e33e64cd787670987561cbbb41c6c7a23af7a86f80527e8071e73612e68ae2b83a9d16a5c9bb45d1aee211000673ddeef008610000067fbe00001072884004024a22e66ff805177e66402013c3fcccce009a226400c66619988004f39eef000820419ddbc12669fb957be14d4c57ab2a185719fffff804bfb800002013c600000010c201ffffe014ccc7ff2ef002ca0019ddb600bc444014c4450019bbdec233100ae21e3f7ddbc164fffabbbc24a224094000001898076ea81f5cbef01f8c61f808d85e688ecfecc060457df3a50611ce66a261ccea827571157739f1020829f04f808efda4da87600271c4e126c4555042783bf838c063dcc0294045187fa68721fde001bdf88d986e8000000e641f45a1c9b3bd50d77c7d506b79b04700469e27706a10187424239867615e990f94397ad29407297d4ea03d2d12c2b5da6a287374364203d00107c003c02f42f9e50dee12c806be874547c452dd2c2bd10088072b28f4a1bfa04c74c1150b3e240ef87d5006a0ace9906a3 (by decide +kernel)
theorem h13_72 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_72 := growS level14 (certifyS [(152,0xcba8976543210),(96,0xcba9870543216),(67,0xcba9876534210)] 1 b13_72_0)
abbrev t13_73 : Nat := 0x8ca130500c3083a083a1434143403c103c1130508ca17040c38
abbrev c13_73 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_73 hosts14
def b13_73_0 := c13_73 62 0x1836e3614d71750945da8b183a0a614a0561fe1614ea9850d261435583734587f61850d16149a574809614eb566cc45fa945769db60dcc5769f661427d8508461420585359614dd1703b16142798509b60e831850d459b2ed839bb5d422d8508359b1a9837331744905d0ed032dd407da52c21181210b587181c118823114262cc171e0e4014188d0d381ba74c4f908c392ae205f42ba80fd 0x423b2227fda6c4c8faab9331ce40d44d764929195d9c5c93bb27b67d66153c35ab106dc9d80877cee78fcae78378cace7efa8c3e40b56656519675673cbd07301000347fef001bc00003c00000000eb3bbe347e2254c61e42f50e7aef2c50dbcb1bc614427f137df30a177732ac69265debd10f5694e331be05de0d3a1a5b9c844e44838c38a7afffd1c77c839d52a849d2cf16334a12eaf781a62f2c790ffffff347f001bc003fffffffc000ea00000000000000759a019ff4b2e05e67b7f180003486869be9cbff0a5318a06fcb1a00d4d673b03a82d032ffcf50531d7932aeedd18ce08777108777ff4a80d289df690ffeb301c547ff8800f2b801ccb7ac23d7db498d2d2c5984d73734e2f764843a3d47b9f67d8e67990182349109fa4c4d0cf90bdfcdddee07fba200260014429fffda0014e86708886f857088a983311300063486aef734279544481990f775ddf7859142205260000a43ffd7780014e21800af77a002f91100033ccd0bbd0de0b26054229725b2ffe6e1d6208e67064c88453a88eb81eacb6f43b08e2452ff681277ac3b6cc47130c342f11e2168e4aca4 (by decide +kernel)
theorem h13_73 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_73 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(84,0xcba9876453210),(179,0xc3a987654b210),(194,0x2ba9876543c10),(0xb9c5834210,0x59ab376c28401)] 1 b13_73_0)
abbrev t13_74 : Nat := 0x148030500c3083a1832043c143403c103c1128108c207040c38
abbrev c13_74 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_74 hosts14
def b13_74_0 := c13_74 129 0xc1b830f8c62c284f30a6b240dc93062a8c18aab062a4bfd9d30a142b7ee4aed3fc9743b1e9c0a81a55aff66ebfd9ca02ac6c189caea0503e318306dd6c1b68a5c042ba99230902cb81bd959976bb4e00dbf10c283323f87840985b062a2c2567b06298c18a5a5c5be39631206960c173cb0626ec256a30a10c40986b05cf8c189d30a106409852ea0bac1b818f8c5cc173daec8524098413cc3080ab230a0d21558c202ac2c2568a0695aba5562ffbf0bf0ccb06262a5c608901f440dc630a6a639a71aed954c1b673095a40e23aae3a3881a572403a69120b0d3bec112a183e9b4144a2864783c5018c224454188c02120131934922c34106c24d06b20d941a88b4515d20b6416a82c514cb09a612cc25194d2899512ca260948b28f4514d3430e06582c1018a737dc00eb0382554433a825d02ba156432c866d 0x47fffffffb80001cc903005b810f47c9ec0722cf1cffadc6f0001d69ff00006bca5db2110e3989bd03c0d727afe981cc000000000000001ecb034dfeff6fe0b3cfd2fa857f02d01b632fd2ac6346791ced91ced04f4c63e772298974d6942f04f3ffffffc4b000037c4b1c3fff954e699eb0540af308a36fff07ffff000f9b4fc4828befd2c0da03ca973fded40d743b74494d3b1d9c416a05a78026f50ea7fe9697fd8000d6b802d2cfcd0001c53bf93b77704464777fb83fffe800bce3f52a13dfc09026d1106b0f000ef753ae13c48d7053fca71ffffffe12c0000e230c48f308393349e6fc77df91ffdbb73c89e608aa002da0df70b3eeabb75cc1c6b2c9b1be558d507760b272fde425836e4f303982c16d071d3fe5c002e0000e2f9e4c5121fd1a43b9fffff5fe20000716984c7c3952c0d2c0827fffbdef66dd84ed59b915b136900e1b787e879a7111afc4b726cd2ce2c003c3bfd4000d600788777e00b40e7bffffc3f88000d6f3547ef95d54c1c5005a1dffb00034855b71c1a0aa4671d0e49a2207e6b69dd2010e1dfcc0006fd18e4c20411e06bed521dd5810e06bfdfc00001fe4630400002657c801be3020332fc2e1c6fe7efe61aee8f236e81018052f70e35a0570c3316501b8eed6d25d61ae607a3b9fff0d2ff600035cf852d0803fe301d6ebf48ffef34b26fdffe14c03c0006b27617f8ff383e36f627a01a371f1cde4003d67fdc000d637ff85334c7fd9c48007acffb8001acca6c34bfcb99338a00d21dff600069d0e4377aeaf9d1bdb34657ee97fa804fafffffd01a40000e77a807facfb5fc4cf6394eb31fac7030e7ffffffc4b000037a5a143fdfb01cd71520bbaef00a3ffc048040278420000d77f87776f00570ffdcf04200b2888f7f558055000000620015000800331100006399a19a43de16440000189811e720378cbfa7feefd107eef858808a1c003c03d0ef00f073d5ac3cc8457f73c2b1a20ebc110958930dc84704a80580576fc20a756a09e0eefcce0ac0017001905212bcc41b908e09601bc14f79b7e187e15bbc5c1057747c74e24b427e17441cd7c031311c87b785b000378003615d3800e65a1f800ef0006c35bbb84447292102c0fc4255ec83f211c12bdf4029c06fe4842e711628d70ae0a4 (by decide +kernel)
theorem h13_74 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_74 := growS level14 (certifyS [(84,0xcba9876453210),(0xba978621,0xcab7698543120)] 1 b13_74_0)
abbrev t13_75 : Nat := 0x158030500c3083a1822043c142403c11281128108c207040c38
abbrev c13_75 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_75 hosts14
def b13_75_0 := c13_75 162 0xc0d6130a754c295bb0a57aa5c891035e0c29aca06f72a31d2a8c1ce0e26323f91abfeab292e04215ef2e7372b9b1b2ed810c0d38bd4fcb75f96ea102b33c4fe25852e07d8206231ec452018240bcc90159a2777789e6692049998457340d3990159960af5902f345d8e1d72e686048e1736f25e97c0ec91fc4aac091b958e7ec184baf8aaa8fcda206f66c0e6b1ea214240a5a96ca8c293623f39ec2517b09640b98a0302fc0b98a0b09460c0bc80387a6c184c302fc2c251923f734b722f2e9414c26d68900b023c601035ecc2516a069c8bfc4a2e62709711ead11b4ad289a545b090811a4204886d59a1ab10a000f2266ea3535f8d3c582e007053c70106dd03e46e0729e01ac260687407e5ae207a80415f832b11850c8f078a0318441889185c20ac38d075c06120125771a3505a3024e06190b621a4424c17d80ba81ad035094d50d121624bc094c4292a51552d814552b225846a48d413a823d364304d6150c0a51b425a84358829d62f60bc49389a6103224444e740815c209e408c90e560cb18a611c82e5 0x10effffffff10003ac09921de00e664398dedbec43f211d679000000000b3ff07380f8f3000070b93a90a7fffffff75739deb000003fd152714be58f1166e9a50f252fddae7b1b0b79e7ed0730c000ec86f23ac4b800657ca1df3c3f138981c9d83c9ccb229793a87539ffd002ffff2fd35e449c65d0e396aceed8d09600721e03792195c39fe83b439fb1cc01402f040715c016967e68000e39dfc9dbbb372323b909e118efe942539e13c48d6f45fca7131643bc0564a464f27fffffffbf0029c50000000077ffb38fad91d2576d2988ef83e19fa6000246d80be46ab75dac99dd744060c512249ac84dae915a1b5b38fffffff100000039fc7fffab804801b733150652eec6cdaf0eebe56b049a09e7c44d684beef8cb26f7c57b874a8d7c5cc367bfb9c60e701e222e0162d03789bb2fbcfde860ded9133c0bea5e837b518a2cefd8fbb399846f3dded3d6071aae1ea1d8b30c69dd1c4da51ebda606fd18e4c20231e06b1ed520ddfef0e0738f0c293ec9d8804f216cf9277c22b4075abb4b264ce9209bea8969b3658dbf3894d2db8b51b6ed39ac5c22f1f7581a71bd5c6ad0d223449dc0641b74fff88738fe6f922c001dc4dffe4000000001837bbe9d078b78334de6fd1efe011ec0e3bc0079380044245e797f8ea1395bde19be5fff9ff8a086003cffffff0003c000df6ff745cf84bb80e67ffffd80000001c6a01176e0f68901ce000001fff88001cffd6c0ceb1d42a6f49f58a805eb2ebbff0143e02f0039e1b3f18bd76ac89d45e5ee5fa5447f43c8ffffffffffff739a7a5ba81dbb83e711fcdfd62c001e4cf3cc10b8fa2efc72753edbc2593eb23473483f6c160787cd27300fe61df4a06d3ffffec0078000e34b5aa3b512221dc4400000cdf67f777847fff78000430484841a98df6f6f84910000520ffbcdee09610004639e21bc221441203a219e00c5df7110ff84f3ffeef0009300300221097330ccc40027ab399bbe11440001487ddd55582154443e8189cdfe014440ae461fe4002147fee88f9108574447bfaac02a80000031000ac4440019bc10e221ef0ae1f6f56f1085599a3dfa19a15d11204a000000c44000018ff7bc000219816cd33ef84bf32019007601102181fab10f7107fe800fe876ccdf110e55c23f6208b531f6001f82f026807e75857c0e71c447083faf855783b83c5a21ac002d00d549730837a6018621e8c3210e841745e841209387ffaac3d417c928727036ad0e619a06c1c8000212d54ff0dfb04b0ae58c714b88aac5287a106820f4ba88b80037d57f98077bddc217bf0401586ede6f841aacb342222b584a001da7b60019aa14fa0d4200c14a59222198111ef0d4a05200cd9ff2fa1c800004e0145740e63bbef0cc5333852c477ffc40336af44410fe08eb042ca4 (by decide +kernel)
theorem h13_75 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_75 := growS level14 (certifyS [(67,0xcba9876534210),(0xba978621,0xcab7698543120)] 1 b13_75_0)
abbrev t13_76 : Nat := 0x159030500c3083a1822043c142403c11280128008c207041c20
abbrev c13_76 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_76 hosts14
def b13_76_0 := c13_76 78 0x173636614bb1731386048d9ea6ec0c5cc22b92dd42056678a069cc900c1202b34c184c20369881bd9b0a400b98a0b5c7d26f714970240d391fa4e06dce8fce7b02fbeb44372b494c908118ccadc0726801a1d01fb5201ed724297c0415f861c683ae03090092bb8d01c7bcea034886890b7016c4318c41b6a004e30c8451093218a1304d4387c50504309205296a10d620a748bf926105c206448c081850b020464075b0210ac016112c2a1807a18a411c82a5 0x6d3c247eb82244477786657075aa68673eeb315726786d8e71781ea5129a720f3ad0102efbd70ece23de04b37f2148ec72798d0a40695b95cd3acdce9ec89183024ef0cb2c938257880e77619ddc4af9a573bb1b9888ed1c16a4ef214a1b406473521e5db3e4b47b7ad01cd280000003c0001cce5b9c2a5f1a97b3cc10effef5fdf0239b9388be656042b479492a30499ffdb50f27cd7c800000339c6c42e257025cddf3cd92bdfef6b8afe87958c2b4b2fb78ea4f2023ffffffffda1c4c2c4e28bff89538b2c99252c086ef2ee20000067fc4000402397866fff8051eeb5411100a2aceeeef845bb11c0224215c400000010e27fbffe012ffedf7703f97f87f6f7785b4448128000003110000063fdef00008621ff80ee6885d4f5b73e88f52ed9bc0fc041f9c41c0222e55f8e8788f592e8dd10437fb7c03fd6777070fc0016f0ac479dc4093022d32f095a002ce1cdde7be987ffc4b0403d5694c81a801fac7c0a69a9759688a3ffbc866fc100561befa3a106a998f7288b0bf3b0876c00ce067703f0066083c00354000461afe2c001993fabf439e01b030df08b042f8eefbc33154ce14b11f7eb16e1ca12da2c3914c314331a0b416ffd32f00f608eb042ca4 (by decide +kernel)
theorem h13_76 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_76 := growS level14 (certifyS [(67,0xcba9876534210),(0xba978621,0xcab7698543120)] 1 b13_76_0)
abbrev t13_77 : Nat := 0x215010b00c7102a08340438043803c111c20ac415080e101c20
abbrev c13_77 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_77 hosts14
def b13_77_0 := c13_77 95 0xac0b9852b4614d6153bd030062b280b06e04ace4925bee6c27f7308ec6bb4a883930a39ff8508b5fb1682a7a3614b197695c614e9959b9f1590387fe7d60d978731785fb0fc8181e613e697e9817ce3fecfe3cf03b28bb478aed852f7a7851c2613fb57e98261433559cda60d85154ff71cc5807e5b456738977a8f5e22e9245044ccd992ee001fa5687517a15d83c9ec0207a6e80e53c066ef00a5fb02e010126800ebeec031760c89c04a1b1e218ccac6328b606151420e44a2bd7630a368424a8ce508b20cc43c08329002c6d004a325270a8d84ac88551074206c40d2a135c30a05a48c690bd 0x6277dea1ba66014eb5c8c87116feea73b8bcd1e4102cfc633dae8b46523db4fe71cfe724dd609850e23bfdad27c1cb81c7d1528f35294a63898b97ae5721edb398eb835b30cc1e663de9a165f10fffff39afc82d82f7dc3563d83787ba5a00006712abe1f701516c4e2a83c0f7d5d279a470bea02e2375c38bfffffff400000de22733ffe00a986d0d71fc5b0aacfea7bacedcce4fdb398c7bd3e3909096ed1c3afc01e9ff03e16693e161f7def1e329880781d6787807171e08bf92e0a779de2d9909a24df69477f8ab85324fdf480f300c77fc3ff88037bfe71042600f0071640c800d43c7cce33a8fa421dbda579e4ff6c4cdb3acb01cc11be374cfff30dbf720e3f9800686d87ce18097fe1f8e2fdfc221c2a6458e7f90047bc66173a75f11a233c3b414d9dd000000eb0000038ab0b50745830788ef008662c7fc9a037b07f39c7d03898df112a4b39c99a328f6077e204fe256c0e61ab23f41f164657b463db6cb433c739ad0fbaf59457fba800192211100009211bcedf00973fffee00096a74c85040278000000011511ffff0009bffafbb400278228000d66699980004f15626b37c2683c001588002110ffcbdcc0a22000002241464de7a22218570000001a8187e776000592011eefff00b23220fddebe0b600000000014708007f90f857110000621eeee10de30b69e462ba64ae5d142eef21092a1131b041250ce0a1a10fb1fde00ef7f01300ecf859c1288b9ff10a765f7806bc07800021ae12fe1a81583fd83142d37fcafec11dd380783700fef040ff7bfafa1cab50b4439c83ce401ecbd2f20d4689fc18eed784e7f8797e90960506eb4ca3 (by decide +kernel)
theorem h13_77 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_77 := growS level14 (certifyS [(118,0xcba9867543210),(0xa59281,0xcb52176a43980),(0xcb984321,0xbca8976534120)] 1 b13_77_0)
abbrev t13_78 : Nat := 0x255014c00c3102a0833043c1c2003c011800a81188207041508
abbrev c13_78 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_78 hosts14
def b13_78_0 := c13_78 78 0x1fa5f08ae8c15eb30a250c26ae3f8be128bd8007d6115cddaaf08b0ec2524aec864bb2412f5788bfc23253ca4c22b830948cbc8eeb08a787eaf7ab7c5d8e1dfcae02ac8c1854b05bb4c2291b0a278bb0e1309460c18592ffaacc183130615ebb79c2c03469213da4a87e821748d40c8151b213e89c112a101c7f0422d50220900127d108760054d60cb3aa146221d0815ccd4e75d5e79329145222a454482f124e2192411c86190f0a2e049a4982924d20f043629265105a48d444c81bd 0xae372ff91fe61939d3c21c2239f234479516f8fff18072f1dfffe9ae4e597cf81eda0426b8ca0f9d38bbf9a99c07870633df8cb6a074a19ccf8e32477bf0e986d1d45f41e5a4946b7c0ae02eff10081ddc54dab645825513cffffff00000000713ffec52dcf64a92519d521e4eab877d5973a021edb7da7c6585012477f44117ddd3f2e93c1625723fd91a79d5dd692dbf501f0f251de0dceed2233cf400cd42452d4c79277996a1f71a52731ffffee0000000731a8c4b579099b1cf3ffffffffc000037f0002001d3fdfe39c3bfc43e3c3eff398c2b015da0d8707109d49464f5cf836f62b69500a7b835849ffaafbad031ccd2f7bd17c9a49d5405f26fdae4100779028800911c73dc7b9d1ad870f54b64738ec824dbf41a3d739e6eef8043dbbe002011e042240010d21feddf009a041dbffdc145c719909104f13eab3c0026d0400019cbc43320009f4448bbcf00a611fffee087f7c3ffc4827867fff7841399dde242215f6eff080804f546342ddde0b3bbff7c4400167feeff80110570df2513f1c897fe1c01e420bb77fbc404961649c2c228b4433bc41dde04508838887eebe23dd5658c87f7214331c4505efdb1082d78a8487780003c01f808ee78708fa9c4f98c45699a061a8000000391b9f58c0fea4b6a18ef7546c39f86c8433fd90f5cf11fd26f72108bf2794c1245950c8419e (by decide +kernel)
theorem h13_78 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_78 := growS level14 (certifyS [(0x96a3b1,0xc13687954a2b0),(0xb9c85261,0x89abc71243560),(0xba873120,0xcab9786541032)] 2 b13_78_0)
abbrev t13_79 : Nat := 0x4d070c08c308330833043c143003c003c018821882070c1700
abbrev c13_79 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_79 hosts14
def b13_79_0 := c13_79 108 0x2ea6f8c1a39b073a8c1b823073a6c289e2fcf20bb54aae0d32817a5309c243fcb9b0a0bcfe177532b1fe5c182be8406c4d8509a40bbf102ef940d535034fc1c4b29845873f454574af92007ed839dc5d924984aeb60c55183472612ba174af160c545580785d4e1101e34406d6d015a91c6d4854e0060e65d834581c6e8d839b9488615116271995b8599aa19964054e971232880e3f70e1bdc1b9a601c76c2d8ab042ea843cc62084c1386634ce188910104628c3c0d2b2c196833e00282c19a32952720cac19ad5511b2fbcc41e903522c9645a423406632886558062c02622cc1590ab2592432c92590a8a0d04a26925508fa070461c8c05283a80e430e8239 0x240003c0002cdc0e62037384461844675a2c440135f5ebfe7b1d34cfb29b40d8739649861d88420347b7e6669980018c300000000016500e7bbfffc3ffea84378e4000f00080b0dee37ffe2001caa1c671fef3167375f9cf1a124f95ee9ef9cfbff58601aa7fa6ff75d8266612b018f204287fe58895f51e50064a8706a34893c99ac861c6d65719d6c3906d69aa96763c8138900794d87333df63a1c07857c669d54c058eef12c41e77680000000077c4e23157ccf78d4886d2d751ebb846ca6b03fcc58b37ee79bcd3b9bc1e4244f477109d21e200221d3a811ff8001dfee071aaed269846b2923a9725dca4d16711b700676f8f98f9349e21d0f48bc2cc079649799e282c3b19dc1b5d61958edf34f28eff04fb0d99763507ce71e9526f29a4ab5402497ce37c53d880909dc69e43802788efffd481eeff00ff090ff081ccc83708e265df9ad2ceb3cc3bde7238fffff0003c0000debf2013fdcf22003b8fffe1ffffff7039b0e00a0230de8139e5e3d919fa1a842ef34c8000023912d7777805100000033bffffe0deee78008884f0fff7800026ccd63300009e53de000104000001888661997de1543f33bb8024aaaef644210ae64c1f5dddc1661a0000ccc0001487ff36f000298900029ffda00bc002600cc4400018ffddbd00220af334418cbc02b977c46ef8496131052000000c5000001898021e328c6cbe1a6f225823800040039800043517c461bf1c211d200da00989c27c198befb50f11585a68a310f8c781480bc32ac44973cb2843b6bb8efea892017d7f0e491fe6fbc47dd6c20bc9c7ff61cbbad1460f7f0b50af87f38437e3c25f21ec03f84f3ff04035d100216dd220d8d116b056f03740000003bf873881a8fb9e61f08fd7f8ccc8450fffd601ef28f04e0568e6aca3 (by decide +kernel)
theorem h13_79 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_79 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310),(84,0xcba9876453210),(177,0xc1a98765432b0)] 1 b13_79_0)
abbrev t13_80 : Nat := 0x54803051083083a1832043c103403c103c1128108c207040c38
abbrev c13_80 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_80 hosts14
def b13_80_0 := c13_80 169 0x1839dc60dbad8535f612b45839c1600f09577de1f371959a034b75f9034ab600eed2e0211f18c08130d1f3ae559f6458d96184816204c2168317206a65803c160e74d8370660e735717611f18a1806701f18b9803a9206e3101de358d9a974a915fecdd7642947f0f184acf6141997fb390aac618509e204c2c81b9260b9f07cea91f3ae1034ad600f1183155612b51806775ff7bd5804b1f3ac1839b260c4e584ad260e69d8314b60c4e98508660c5498314c60e6798535960c5457fdf8601a0183131614d4d830625601a154d244edf40d52aaa50ac173d903730bb655102614b1c8faa9a4cc18aa30626ec2850afc8d2ba551a0695c9716fafc8e288d952ec888b045a2dab7ab513da1bb1886dd3215fe03a2800f094a2ccd48b78182dff08d805414f448aa35a10556044a8606b7581b1d80689c80fb803442289450c8f078c2244541888c09c19683ad00890094cc298a5514a22550ca9194632886d505b11747a2867514d22d840eac955ad136016886c981e623860e880e501ba27144e488d9099a25a42a491652ce225c42a881750b8211f41b2825d12b2057432c866d 0x3b6b06df344f4fe3bfbf76d54e7f30ab3db3f800ffbf75c00eee03ff867fbf1fa752238fbd349e2ec9dcbb462a23ecc6e077487b1c87ffb501bfde752dfff82226f1b57963678ae98e37f221662b806be752bd408d2a44fa8e3af1d69f4d40399c5c87995ffa82873894c878bd16f645679d8f79b665ef5536827a61e01d5e72710c919661145c8d2bf85e0ffe208b37cac4fb3a4e0c4a399b836866020c40de7fc6db91395ec43b90fda806df741c1d59ae759907a6071cc9a76860080d7cda3818787fdbca78e7ccfedcd64384053ba280c421511b834ee69c9728380dc69c4065078fb4f719277029de1be2c299e9dc86c588b40bccda77a7ca4aa73ae74d3aaa5811786cb309b5a79ebf97ddd904ea54d10166e727b0e7da0580f60160b13bd577921a3d54b35cf30109e313ef35bf3fa97ffc044cf64e9f7b15300cd6a49be1ffdb5646d6c2b3fb73f5686b1f61f1380da9736ef4f0864091339b5dc272962236d89cfffffffff80001ae68f415a77944a077691f08e00663083af10a5a2e100c60398ffffffff700003993f1cd35906e1f39875cfe6fdc4aa4df6fc3e9c3000d33b2f9a2d4d1307139f7e7c83855e34071d10700a96bc7873ac3febfd5a5c21a4ef7f6a056cd858b07582dc5a51a76f64e2b5b1adec6c84591e74efffecf1ef1003c8b44faacfa886e39a088f7897385919d4229b9a7485713ceac1ffd42bdfd400e7fc054aff807b33cb7478379cbcd8dfa8727eff8a6f33c1f819de80054693cc5c03977b3c8e3738fa51fb9d5f37afed5e51b1eb1639fc7f7fd35828831d5785994ffe47a8da651881b001b3a9c6fd29968010024da1eb014c50de9f8e6fffc0005b000037943f68fffc5c1358799d961a58b5539d4e7b0ff822d11b69f974a2131fcb38d8769090a9d2b8dfaa9522337801e99e439215db8860e638a84c0348dbed32717ffffc00280400e3003848fbc3bc0d6a9ab523f1b49d37abcd6254a8bb269550ca74d35d139bfffffffff80001ad579ab192d1764dbd72333c253685b782240940000148c3c37bbc258000210806e7ff84b959c4604413fff090003f791076ef04b2fdf0012093ffff800023ff66f03175de6662213c48410a7f777800497ffef00004ba23fbfd9e13d044401888000291080667ff853819dfff99e15c444cc1887fee782100594447bfaac02a800200310008003311000063fffc0000402bccd1bbc0cf0aec2200a41fffe0cc04981c6898175cbebb4df40e777c03c03fc00802b22c902d0ffa50885b01bc6a0823a0038c1821b4af3b144101e63d9b11dd68de1a88a4c00c201fd54f92687f8848b9f045b3ffcc01eb07cd8a1dd953ff8011475b605a704f060e4f0b7d00ec004e008c009888c9f06e87a18066dbc0c035bff402bfbc44c33070e38ca11c0001f341442b5efce2073fffc00350005c5fbc27563e001a8797263441b005c2596c8370f1c12900075efbc14fe4842e711628d70ae0a4 (by decide +kernel)
theorem h13_80 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_80 := growS level14 (certifyS [(84,0xcba9876453210),(0x87b3c2a190,0x231078654bca9)] 1 b13_80_0)
abbrev t13_81 : Nat := 0x55803051083083a1822043c102403c11281128108c207040c38
abbrev c13_81 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_81 hosts14
def b13_81_0 := c13_81 128 0x1820626069c545e0e4e12bd852b147eed537ff05f2bf92e23d6a9fb00471599e2c26d6a06d80c0d612c0c5cbe9bfb5c7dce6e4c4d814e9f80f0913bbbc4f334b0945ec0bf0b02fc0c091bae571eb9a0cab3d84a3166b04022a5c1d2f9bbe80f099e0850c091c2f4bc7db6d84a303d44292dd7e56680d4b37b47dbd8d6a2a519a609dfc4313d9d7c5553f44c0c9c494e7d610dab34c5a7104ccc42593c29e3803584c0d0e801907c40c77082bf04b66d2881203c1e280c61132a980ca2c8230b841507590f380c2804480495dc6824e64276f480b46049c0c321c24b0a86910e621710a4817d80fa8169a6574dae1b1d36aa7508689088a150424a8491890a5604a6094512cc2520ca8894d10e0a54ae645ace73e410d2102400c827114c2099408881eb0902219503280e5 0x333546e0a9f71aa9e6cfecff90f001df1ed4c294643804ab9cfa8038699844ef9cff718d221a35efa77315037882bf6d48f2b28ea4568a0b5c3be05eb8e10d70e47158d6902e5e83f4736550b17a2ae88acf384f1235bd17f29c42a09dd4f3467b877d583d9c3f7f5d073e7c21557c407a53a84db60c7663451cee207480000be0fe755ad5e97fd6a2a1bd4ab02d004db2038c627493f3b218839ddb59ab1805311b49cf8fcd5086b267706363e3f4bbfa43afffffff100000039d659a9cf5e59e21d6c8000007c80001cffff8ff580b700388008000e77f97f9d6d607b66c6dad0277c553ad1f786b4673ffffffffe1ffe36f9f7217f0f70581d587c858f77ffcb9cd7fffffffffffa9cd0d44e04a062601cdf5fa5026f458a6f18b38863f074f1bd9fffdde202a001ccb4bb48088649ac3c84ef944b76ed298effffffc00258001c6ac52b9bd7205c9cd53624a42687ee9cd0384f10ff7bba38b01e162f55ecde4effbff2458003c49c47f2e42911fee3677997455e5b26e37cf3dc694baf03267f9e4b47b7fffc4030e8085b21203aba479af12e5666bea0673666d9a827a593b3a82aa5730366eb2bbdc88481583ff377b82584001187088831d8df330010a22c3fde0001444000148840333ffc29877bbbaef0299cdfe014440ae41000000097f000000000a643be01f9a4164000001880055e08771177857000042500000661f6f56f1085599a3e043be15ffff827e00020bc3fffc18809fef780004311000dfff0a25bd80631a4b2ffcb8008008f339976876009f5e01fdaad24f87f80037bfd14035de730e872000f00c50de95422082f53333116a63ec003f05e04d00fdd4246783f957f8521c01d6530052d006784ffb087afee7856d2d300c5ab4014e996805ecd300a6d2a600cdab4014cf100306ff887dbd823effec003961bb27888395514c5e2386fcfa61dfc2817dd1140137b0f84779c5a01a9609fed42100007d94c0149b0da90392dc7210dc802a601600c73f2f806a20100a4c2211f0efe803a0118138614b024ca5 (by decide +kernel)
theorem h13_81 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_81 := growS level14 (certifyS [(67,0xcba9876534210)] 1 b13_81_0)
abbrev t13_82 : Nat := 0x5d070c08c308330833043c142003c0138018821882070c1700
abbrev c13_82 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_82 hosts14
def b13_82_0 := c13_82 56 0x158030527ce58342b60d1c9035f160cf99fa2eea668c1a1b309492fe178513c406c4d84a466135c102f4c6116290359e5daa5582bea61161cf374310f318821304e198d3380624404118a30f820b0a171e5e4496ce9f1b11fe8c2b056500c8459a0b2059c2228241200a033e02284851438208b98181180b007401c861d 0xfad562377cd319b549a5cd0490872677ff1f25dd38bb74e3505ada22711ba20f60a12ed85ae1f2a3ba3423af2c1d3df39a9694274f3f2356791163b165a59a613ac1ac25633e6fa8715f801c3801e3fc9dc2a778f9ff09aee77b171248fc1ec824f38b2cdaecf86cee753f7e7ffccb97ffcf3ebc4805aa6a5999e40807fff9a38000ebcc74ff4c2bb6dc3bb855805bb5a3011d5f8a4b4863a4b6389568009e0f9061cdcb15b33c71d0e3e82a676542e2bfebbdc340001998000290ffe6de000531200053bb800178448001988800031ffbb7a004415c0000018ce000001000ae6029122dbb72f894b6de0f73692441cfff000b5cf8365be248074000cc2580003e4e2ffb0e41807d183f8c35b3e1e827804f00fe13ee7d810d5f1fc270005ee8d49d688b43b0f81bfec421000abfff4001d855f73c4c4932e400c3bd26f67072056cb0e8a3 (by decide +kernel)
theorem h13_82 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_82 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310),(177,0xc1a98765432b0)] 1 b13_82_0)
abbrev t13_83 : Nat := 0xd4012051083083a103a043c103c03c103c103c108c207040c38
abbrev c13_83 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_83 hosts14
def b13_83_0 := c13_83 23 0x185086587f3d7535a5d91e881b715db3ed66cb25d2b65669e260dbac2a3640a6f303c1c90a911541d6006586d817103ca78c4e128365 0x41bc378980974b0ebe8ffc49bbc283c1e5000007200000fd9ec4bae82c8f75ed9cc768a2f66e114293caf57118ac874af279970ff9955e94f687b5613785197909d1dc0f1c89119775f78fad119c1ecd6c3c517d000002b2aa875ddd805b800200330003399a19c63de1658444018984bedc6cc8cbe1ce0000023fa980942a65661847c00002b64493340fe28f78ac0a4 (by decide +kernel)
theorem h13_83 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_83 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(0xcb98a260,0xbc28970543a16),(0xba978621,0xcab7698543120)] 3 b13_83_0)
abbrev t13_84 : Nat := 0xd4112041082083a103a043c103c03c103c103c108c20705103a
abbrev c13_84 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_84 hosts14
def b13_84_0 := c13_84 67 0x58d96111b4544133501e1240d3a4fead040bcdd2e8e459b2c5037b35a180511e6e446e59686524baef511e1d40df0911b954b8b916396f4b8cc8feadf40bcc4580240394c0d41d383a8010e8130e0b8f0724024844088c0eb41d780040f0840d21e7400400ca01120120d84172852510ca059651ab6075c0e309630aca2d921a0cb7865e0db61b7436f839827180ca01b4232cb29 0xe61c2b68dc99be63debeadc54ac45688ee04ae1ffe0002003b8034364a7ffad79d719b96a733869ad3c85c665e71cef3cde9c9d75948867da755a74165bbc85436bfcfe29c01a96671203c1be51cf68e73b0780a01c438a4e200000000ffffff3b80c613fea00192279a31ce3ffd6c0c21364fdc5699ca79e50000000707ffb38cb4d013ddf4a0223d82947b8faab54bd1f7ea4db2fceb8ba11ef6a55bffcf40ba60202157fcdaf1c79f607ffde40ba414c5b10277365ef7dd60000001451113266b002c84001188000019de20df332e0ae1deffbc120a621800a6000000cc002a00065e086698f78570000052000000c5400001887dbfbbc42156668ef10ef05700000062888882d5ddde0bc04981ace89391cbeffffdfd087320cbb08458b66a1f0838fe6fe0e7f40878908bf4a2e72c457e00081aebf8215842d84039fbe260c022ffffdfbe1141c35801cc3c8cf0711403f805a1c1e13f005437d7a88047a41b84339be47c33429e01693080483915ff332c11e396cb2e8a4 (by decide +kernel)
theorem h13_84 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_84 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(128,0xcba9076543218)] 2 b13_84_0)
abbrev t13_85 : Nat := 0x3d03850043083a083a083a043c13c013c013c0184207841c00
abbrev c13_85 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_85 hosts14
def b13_85_0 := c13_85 21 0x61200184ac7612c618484e5a30e81c4dd03b15c403400c8e1701de402530482e161b6c33d86b83a5f409a4330e329 0x404edfff24002d877dfffffffffde4007bf487bff7fff77f87b6836fb59b4ea4235fe5de00002014ef0867fff80570f59800080534444001aa2223d5578059777e08882015c45486bbb7c2c887ffdd99a01753f9079bcbdcbbb9a3e92c23ee98097802a1c5be85223c447fc31330a76c3b159f24b311e360cb8e8a4 (by decide +kernel)
theorem h13_85 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_85 := growS level14 (certifyS [(152,0xcba8976543210),(135,0xcba9786543210),(84,0xcba9876453210),(67,0xcba9876534210),(0xc6b1a0,0x610987c5432ba),(0xcb95847361,0xbca5431987260)] 2 b13_85_0)
abbrev t13_86 : Nat := 0x2b1014d00c3104e08b2150c0e30114c114c0ab00ab007001c00
abbrev c13_86 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_86 hosts14
def b13_86_0 := c13_86 53 0x5db32d68626614dc176cce55283d547875fb3c966c854ee22961fa25fa88966b925f87a182e7a60dc156860b60e3897532d61425d3854860c529530bf5a146154a60614d558526260dbf1839d54911a923cd2462d606180601c1059e4434204c13ba86714cc880ad4158a2a545438ef011e2295446a8843f887611c483a86d1 0x4b3b8775ea28006f3b873379886d7e27b388e388000124d22c771c7967dadce7714503c36c4879c6701bfb95b02378773e2bee67d2239c9deff5090a2bf446a3cbb7fa264509ed8279ec9fcb6f0278283a87398da27a7ab07146c109eb800a220f3e9827d69ae6800e68018623fdbfdc0e64f44e494db00083bd07cbe3f034b1c1d6f8a793bd7500b9ce21e68da1da601af3bfc3d287450038af863a851b12700793cf001608d2232c7b0da4ccbfa259bd9dcedaae2485e36b71ecb47e961f605801cc5a861bbcda1c91ce07ff9a312b6257cfabbfbc7ffd8f4b1c47a4c20f1d47f36f1000006228dddef804d9788aa42013c450bb778002c87fe7c000029eede3122000ae000000662213a9ceef0b6212fffbaef0b6200046400000c74f6b47c0f7cbb0ff10a4008c011bdf67d4622b17a719708f9e4650a4450c3725eb09383d6781445be4023e83282bd4c96783b1f3d3d1511c0308cea6a4 (by decide +kernel)
theorem h13_86 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_86 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(0xb9c810,0x89abc76543201),(0xcb98765342,0xbca8967325410)] 1 b13_86_0)
abbrev t13_87 : Nat := 0x155070c08c308331822043c142803c0128008c31882070c1608
abbrev c13_87 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_87 hosts14
def b13_87_0 := c13_87 55 0x306d30c281cb0a258c2895a02b32ba964302fd2c2524b0249081af8b0948cf557fcaf039d081a4caed506bfc5330a278c26b8206b18b44448ccb12329c081c7f00dcca1278221e9e508799121808a09040c096f0a10a15187c1052b6bd012052c796d9d3e3623fd50a43948d53046b14a658c8a1502116281281392072075c092c01d 0x22b0841b34f55951e40003b6f9080800ea01e24837bdbe06d91fe4d34dd9c0133e824d9ceb2df2ddcee003d0eeffee718e641fd01fa8110073b8000017ffffe800ef9a8fca7e4eff911e42a70d5835704ce3cb1b8f892562f72e3daeffeff01101010ee39aa057de5843e7509521871804f529deb69b3dd2c26568eaffffe403001601c5fd05bb147fc7e38cb76f52cb4ba4621f4aec9e207e0d532772819d3c65239bc97b3f00300000a250fcdeee097934a86444144ebbbc0020920ed776f85100000062100fdfffff0b620030ce000a6ef7778c8882b9f8000311000052ffdaf0000962001fde00145fffdffe0014c0000018cdfff022000ae20205dfe0144b7d1aad2fee5f86000001efff000b6c395a0288baaa0a00023f9af61b8413206cc0dc155fae0024bfaf28e1db74903f0f593f8c01cffb50a801170df144588b09c9661bd96f64907e80157d95f876092164d8e8aa3 (by decide +kernel)
theorem h13_87 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_87 := growS level14 (certifyS [(163,0xcb3987654a210),(177,0xc1a98765432b0),(0xba97863120,0xcab7698541032)] 1 b13_87_0)
abbrev t13_88 : Nat := 0x24d014b00c71032083404381c3003c103c1188015000e001c30
abbrev c13_88 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_88 hosts14
def b13_88_0 := c13_88 26 0x2971b8bb6509939d6bb2263095babf238b0629cc29992d3fd4b98ac2e735a0728a811080fb2032c027861b01504c21c1c882811f028a511482682c5 0x128c937601e508e73dc12bed3fc34c24f301a5332bbb691a695fa5a05a169e6f5338afe3df780d247ffd4d35ab7b1c700056f8fa90034976981e3bfc41160fee90fa829865fd513f843a11b7001b7b39951a055eae1c1c5bdde21de00000af32f3a0eeef0b70000006643fd99de00a7310feeeaed0b716c7cc7251a5dd0f5275d11ca9679bd047e00180073cc19b61b900075f2dbd44224d23eb5c1dff100f9108e06e50a8ca3 (by decide +kernel)
theorem h13_88 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_88 := growS level14 (certifyS [(84,0xcba9876453210),(96,0xcba9870543216),(0xcb9821,0xbca8976543120),(0xba8732,0xcab9786542310)] 2 b13_88_0)
abbrev t13_89 : Nat := 0x255010b00c7102a08340438142803c111820ac415080e101c20
abbrev c13_89 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_89 hosts14
def b13_89_0 := c13_89 52 0x5600c181d945ff8f98342960d97d7695a74ebbf1e7aed140c281d30a6b0c1b22309636bb49fb09e92bb1d53e71e136e183614560cfde3cde9aa290062afd304c251daeefd8821700fd2b42bb0781ca780e44f075f7619123244a44984320622b724a11b823314c4a82c5154a57f2404512b2209fe0051f026205a494a82b5 0x2882603824ffc3fc7dce080053769b6a736f567de81e02d1bffd774026024713898076045ffba61e7a7a301f7c6284f363acdc076c64160f7db64b324484549c5730000afc8fff38e760a1447bc9dbcee9229aecc2115f247d9ca3043e24907c732fd7e8e8fed8391dd7e1b0e8d09f94f9eda658e911deb5e93c9c1864f2db57ae0ee87ff80000000000f6b4430cf3bcd4b1c6339c5a7c0f7f3c1edbce79e2b8ba9c38a17d2895d8168e71e82577fe196899f0850b80dafea5388fffffff7000003983f7878799f21c5d67400000009aa7440084027aa3fffe00137330ccc40028b33999c0f4cbffffffe14e4de918199857fdfe20000015c8a6779b9be16f887f77777857000000000053e2001fdbde15f5d5f896aabcbba37829c1f92d0feb041fffee91011fc8c2bcc3fb48ed18622a6c070b5762bd21cdb9872c87f445c6b077202d057bc43c035fd2778c089200500a40e8722aca4 (by decide +kernel)
theorem h13_89 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_89 := growS level14 (certifyS [(0xa59281,0xcb52176a43980),(0xb4c370,0x34a98065bc217),(0xcab897534120,0xa8c7b96315042)] 1 b13_89_0)
abbrev t13_90 : Nat := 0x5d034c00c308330833043c1c2003c0138018821882070c1700
abbrev c13_90 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_90 hosts14
def b13_90_0 := c13_90 87 0x60e4c9583095d4cd1830a75d4a2574aac5d911184a4955f685fc2eb2e82c1a15ab2c9c8177e205e98ba554b068e4c289e30948cbb54aa92d62c15cd3f45e1161d82bea59b119845395d8e898458a6135c102e575651a182ba360c2a983436404a2d74a0160ae817d5e55e240d76f3756eedd116271742e40e3f70e1bdc107de0d3386224404118a0cf850a1e9c712896522d924f209c498c2b194412cb0fb29920e96c26912ca211663a4903946820087e01cf058289442428a1c1045cc0c087bc9812e501c8c054e2a187520ec21d 0xc2ce8eb36d45df0eebe25933147ddf53b86d4c9405a8f4839ffed9ce7e34ae04769fe312fa929e57ffc5328c1a088771ffffee000b40073c28d1654a98f78e22856e0963c91c33b9c9131db4dbde3d3dbffffbfffd00031d60000200017ffe8ea92ae5e665f3da89e4fffffffffc00043cb1f548f68c0f2b1d555d4928555e9707793eed03544e2f673a8d1de0d07682a9ddff941cbfe457b19b1f0d1ae7ed9dc8954e7b84f4321cfbad5754d785cd8eb700177abc05cc730cf9df59cc7cce6fffb005480b07f3bc7f6f7f45fce848eefffffcfffc40037d0000030003c00399775ffea3a97ea71532bff61d1b3e4e380ffe8ae400e33a00307af488fa913dcf0294240f6d8b23dc4569482576d498ef3341678262e4887555b428720360d8e3b9ba37e01d26b8e60a17c3c3c69ffa2f6442240c4422200cd3ddeef008b946422201251daef377828e4d22191105129ef000083c0477bfbc02baa207e5e77059ffda00bc002600cc4400018e6eede9111059fbe000bc4087c483782c8cbc03ab3842dc7aea55a2a197427c2b5b10e2979119447e30280072bb3ad9b6238e000001dfeb19c8f88f68b75c5c4580c0bf872575ee443d57315d90fc1f000780476c6d8833c3b46443b6c804801ea517e830f77ae4786a7d44258013a5e3de073673b2ac445a1d87c0dff62108005737a14c37541e803387525863ac1fc20e455b8fb504740000001ef5d3d23d11456df7807a05698caea3 (by decide +kernel)
theorem h13_90 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_90 := growS level14 (certifyS [(152,0xcba8976543210),(50,0xcba9876542310),(0xc7a6b150,0x71698ca0432b5)] 1 b13_90_0)
abbrev t13_91 : Nat := 0x11b034501c3083a1c20043c0c3803c112c012c0088216041c20
abbrev c13_91 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_91 hosts14
def b13_91_0 := c13_91 74 0x309fb0c27f22e403081bd9a06f84f716d7b3f7b93c2900300b9cc28fa205e6e7f568309fe6c27ffb0946481a04b0a00081a01300620c2526a06dd481b6db09ff481a09103024bb2412fa6fcc0bf1205cbe7f4fc2b2e54c02f4b08ee8bf624308eea8179d2ee4aabb78e2414e22dd2d83b6d60726805e8e80426890b8f217a40068b870f80c20e3de5225b04a38fc430826114420844652851f101388b60c6c0a539b96006a4c03c226841d09325254b261601e819d 0x16be12d632789bc3adfa17b08a294b303dd456db0d2d8944d3df0000ffff0fff1b6b19f6cf32af6f27740c1c2003019036f51b48b5f7e29583dc1a6b77c063fe21d52acccd165c27291ef20f9f0bc5f95f9cc2e56b89994a198ea495643fe3f280d63df5e35f51f7a19e400000000000000ebfae98e4f746839c5d718ce83b9cf0f9ed7deb220d5df321ce0d920a5a5bac6c77418aeaf479124c8f2b7e375b9ff81c6d44b538f1c9b3d73a9500fffff88061484b59ec6435233a80215fcdc0016071e9f5ffff6a05b3639e3f8c15dbba7b906753c3d37e8f9deaa659daded4708ea7d16d322274df1c59e01ffffb5018f54dbb68952f726f6500f8679e2bdce2c0001ffd3fffe0e79c5bd3327de2fc3bbfffffff400000de172cb65f9158621e5a944c488eceb16f088002b52fdef00092a21dbbfe0147ff88800804f99866620013f0883df7800570898000000530007ffff805300000000000b221ffebd000a7fffc0440402bef110710ef059997778666905b4f80ee4af392e97df1e7788ffc839b104513884b03befe1000df83f9a81ca5a57f86e0b547435b4b20c330013e94958ba22800002e208f5f03912045fdde20f0229578b541d9f501183f2726d88e3ffe0001f87f878187f9849c21bfeef360e117e61ec2e88b6168986610ac8e46a3 (by decide +kernel)
theorem h13_91 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_91 := growS level14 (certifyS [(67,0xcba9876534210),(128,0xcba9076543218),(0xa9b7658430,0xc79a4b5680213)] 1 b13_91_0)
abbrev t13_92 : Nat := 0x1f031900c7082608260438043803c118c018c0170017001c20
abbrev c13_92 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_92 hosts14
def b13_92_0 := c13_92 16 0xc1b9c296c74c27e9af07a8bb4a1306cc4bb49f82303800fe021407d85a902c256258948381 0x846694d645e6d5a9f718aeccdaca3b299ed0000000ff4c00077ffffffe0168000e3a8782f8407a7d107d5311dea7b38d7f03edeb212cc6fc7df6df6ed4ea11108570000000de222afdddde16cc22bc942c4e5fe27ce101ee94ddbe21140efe0fe024fd9e64e31142a0c96e6a4 (by decide +kernel)
theorem h13_92 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_92 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(33,0xcba9876543120),(67,0xcba9876534210),(0xcba59281,0xbc52176a43980),(0xcab57463,0xa5c9843b76210),(0xba97864231,0xcab7698521430)] 1 b13_92_0)
abbrev t13_93 : Nat := 0x10d008b0047003f10320834043803c003c01a4016800f001e00
abbrev c13_93 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_93 hosts14
def b13_93_0 := c13_93 61 0xc02d5300d90c034d300d24c034eb00ceec01e22e3fe8c01e0ae1e243e75cb00d22c01dcae3fae3e5f02e3e02b8fecb00b4ec0098a8d7f2b8bb4aff672374083c01df1eb177255460e70f00cf018987e8215fd0f03098608130b40495b8103661e71987633009b2402b07c02d65809cee027b5009f70220204fba5ef265772a61a65301ae31446ef84510fa49241e0b4450e82484407f81e1 0x25ba59be7fe4580e68f8a5e0db79f2f0f693e9641c3ac140e618e75d47c378e5e3f9fff60003c000039a96aba954979fbd4fe7772915f04797a75013300ad211eb13ac3c13c3ee1ed4f398126806708e8f79d5be59de43c5dc06fd19010ffb299b8e25a9fbb4fc8b5d8e7ff0c00f438f43ce7fff4000b0388fce697fe58186fff1a68a854dce645a34c4373bc800bb80def0cdebc407e331cf61ffde00878779a678741b1ea83a34ba7bccd0e553c639a85f4e35cf6bd1b9ef338001dccc8001988775bbc013664aa911004f1110000000a2277be000126200000cffe88880004f115aeeeef0a2000000c5f93339a10c1000000009a0981da2022a21e13c3de219a0414fffffff8047c021fe0dc21ffb99da14f77bf677440aa332ffeef00a7fdd70222201644455fbbbbc2c8a7fc4466851a20000000005b8b3b0d15add2ee230cf9041e4020003bf0e0320222cb15b9e1d8e950510f4ec11b1fc12fff8985a57a239e1f909e1106f8377cf7c4582fe0e9b49380000003d950c8419e (by decide +kernel)
theorem h13_93 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_93 := growS level14 (certifyS [(84,0xcba9876453210),(0xcb8721,0xbca9786543120),(0xba7632,0xcab9867542310)] 2 b13_93_0)
abbrev t13_94 : Nat := 0x115008b0047003f102a0834043803c012c00b4016800f001e00
abbrev c13_94 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_94 hosts14
def b13_94_0 := c13_94 37 0xc0341300d94c0365b00ceec0098300644c0098b00cfec018bb0063ebf811b00d8ec01f8b007e43e59f2fc79ebf9722fbd18bb92ab481c99cf0787aa1d0d605ba6b07c9203c0c0a4ec038bd8880813ee821f44d083410c621a2407f9e65 0x6959818d7fe2a5e9eddff4d33aa880d047f1436f438fb7048e2355e665e58204207da29ddf9e09dddde7bf620061f62243e738b0e864a0f8579bf50f799609e109ac0260016021e3be777f788087d9a08673838e7eca17fde9bcf47af8c3c38b8dafef1010ef0cc08e7b53c2cc04eed03790509fd20eee22f3d98c553e820a491a794437dda3d475a773a2110033e2000000fc8af780002480f666def8514d10841aa23bd9e00137ff88008004f99a66600013c4558abbdf0aa101feeee096b99a5555330b6222afdddde164c1700a04bf65f6608d89689232ff3ce312401dc1fe024ff0ff0f01173e5901ac8abbbde0076a61d0c19f (by decide +kernel)
theorem h13_94 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_94 := growS level14 (certifyS [(0xcb874321,0xbca9786534120),(0xa7b65140,0xc6798ab103254),(0xbac876543210,0x8ab9c67452301)] 2 b13_94_0)
abbrev t13_95 : Nat := 0x111034c00c308331822043c0c3003c012c008830883070c160c
abbrev c13_95 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_95 hosts14
def b13_95_0 := c13_95 133 0x42bde51287c819e311e2e18513e61448d76a9556750dbc3e79fe81cc5a30a24a40cff1024d281af89df7925e9fae3e06bdcc0d5caed52ec18a49b03ecc28a00abcdc2b301ae0d4440b0badfc2ebf3c81024ccbe6f8ab3a8a399aab02f56c1cc19e08a8c0fe4b073046282ca8a54ec289eb02f549b600869b80c02f9300d243e4a79fca84b9c9dadda06374308868cc36feb28a552b723c303fc8c26fc2e0ca2af77c27d2bc2db8c0b6cec071fc012fc4212988595de03202043a102437b24998d3388024406142887418833c16087a718e82490cb609f40ae904944d885201ae125c22d4e339c7728ec71dc6360329045408929124a25064c0cd015302af814724881d1432285462cc895242a187514ca01d2073010554548a26654cd0988181028240d4460c5330462120501c8839087300d501a8835 0x23ffdc02d0003cd686b90e26ba11573befc8695ac49d9a39e212ef382cc7fc03de61cb8f6a4f55939faddfddfc177c5079401e6fc19091207322450e8efb063a0f3ffd002b4f4c309c400000000000000ea2a9fe3423bf1e6d4d78b49712d98d4f3c5738c2c626ac89e521ad1fdce05fe6f18a33130230518e21e7893794a013e75ee0011ff4bffe2734ba542a74b955273cf1d2b44cbbc941dc85b6a5e9a23b74eba2383be45d2486db2cb4d42002d19c548575b228c27ceb8bd13dd7734751c5e6f9914a27d646fb49d5860a5d1423a9fffffffffff60712ff7b0050000413a80084ffb00000f39a8c2cd6a6a3c88df6c55a0eb606c0d6854edaaf810185f3531198836f8db4a432714663689c4009e5235ae3dc0ea59911590069ac03bc3fffffffffff0de0158985886ad5475f78d0539d2f6fa733ffebffe200b46bc4cfe7f3272dc33adcd4f5f40a949f1d76ea1a03075ad0c77fffe0007804399c73bed66dcce33b0fbacc6328c2972c93b8bc0037bf80047cee75614cd274ee2e7504000000003bece36b09ac3164d579c46edf41099000f38887f7f7787ff89b43bba9840000ba7bc1c58d400b4d676f509bc7ff11a4d9308464a4541388acb3998e6932ce7962c9c5df27f9c1bf1a744ee77443fb77f7f7980904b25110cfee0a3ff7bbc0023dcd3b3191051115899cde0a32dfeebbd09788845550c2786800031bd5d9e600015c85440000002c87fff6f80029c40001580000031000000339fbbbc224415fe68f8906f0572dff0022092400000662043b9ffbc16437e1d4db3ce5fbffe97fc43105c092c11ff7194187baaa50c68878818085107f0004bbf8480076db9e2043d3fbf852ceededa1fcb3f429e001b98de12b4019c221a701e85778606e0076057f33910c679f84adfe220660076056ffc502d967e85262958358457f705043b0f4db980835f2218e1078002001cb63abda1df3fc00b7c527b2988a019f0400127e3ff46008bc00380077fd9c0443de8469afc11c3781ba1cb411f860ef81197e98533cfc25004002b6ffc881addf1af0d600008cdff00af18de520eebf2014907f0940000003700007dfb108e4150ad28a4 (by decide +kernel)
theorem h13_95 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_95 := growS level14 (certifyS [(50,0xcba9876542310)] 1 b13_95_0)
abbrev t13_96 : Nat := 0x14b031900c7082618240438143003c108c61884071816101c20
abbrev c13_96 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_96 hosts14
def b13_96_0 := c13_96 85 0x30a508c29bb206d26c29ac292dfea4e5a2e6210c2951302f5ec2940a96c6eb97403095d080d3a2ffae0c1b14b093f2b8e22309f92b8ea4b0a6e681b67a06d92c295a309fb8c25013c79dce575830ad6137d174a075cdb5584fca5d4971739ae7ad3bb4922e95e2b4e892e62b2ba8532ee474ad53b2550842be270ada3c2361d06d08a22a22a248fd2818ce401518dc2890702d424a8c85d10d925604a64932124521a1422caf17152ad925b4486a1054a161489c8128c006d4497836da005240ea82712933037416680fd 0x294c222b3389930e704c000003fafd37c695fd89a7720339e07c4b2e2814dde7980bdd217b66219bde211eb9e2a6fac77a1de0fb8d5ac881dcbc43e08e54a6f03ce9ff076689e6841d5f720188ef38046f7e0197e15817799dd05e31d1ff37bc38b8caeeb530e1c5cef5dfb66245aa9373bffffffff000001b67b3db7c6478464ea574ac52226f1d8e6dffffdba4020081e7b0e9c6d711adccea68f148af6f4a379e48dd3db227c5399cee13bcf20e1acc0ea9568e8a117226b8f7fffffff8000044e68359e490eb60c9c57f57fe4cd036e9cdfff700a763990a3cf000c581028181b40f589180b843e389b3c687deaafa7cee891b6e17a5a6911e4b0d295f3fe130e779599a9015f176683e800002ffffd0001d693f06229d77ec4ea67ffbc5f6db9c0e70560ad9f415e621e4c21383c53ea3a6f1e6441e223c01c73ffdff800000009be60d9da3468bd42ea98880900457c00000011cdcbbbfb802880000000025e706eff7f85104007bc4026d9de2011f10af0000012009624417db760165e2000066014e000000cfc7c338383c2c80080031410000625ffffae3e812ff613e00d5050000cf36eb44c3fa69f0f61e95877ea1dedd42c0d4fb000ada5804bc20f090f006e520ee2d0451e9bf604434caa2fe1eb7bff4839d2e9fd0df22042700e004b011dd210fe1cb4f7d720f78d30d21cece15286e58263ed42552ecc0337d7ffaed893b62fc40c45002575e1e84bff94008e5906800760506ea8ca3 (by decide +kernel)
theorem h13_96 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_96 := growS level14 (certifyS [(0xc59371,0x5ba3816c49270),(0xba97864231,0xcab7698521430)] 1 b13_96_0)
abbrev t13_97 : Nat := 0x115034c00c308331822043c0c3003c012c008831882070c1608
abbrev c13_97 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_97 hosts14
def b13_97_0 := c13_97 240 0xba9642fd9beac2bb2e3fd2c189bae2d7eb8bd7afcf20c25232fcefcc15eb308ee0c16ec2aa5ce81773aff14cace98aed506bb54aac70c4aa94f9fc43e8177530246ebdf8eaee4acae5c42bddf0ad2852206089f4af2137c8834a2226aea2c9d40b7ff82b99a0b6e306e9380ba02e2a74b841b9e112c4044b160f924094bf60fa6c872fae071fc03734c459ee0130660986e1612c649e0887a7942127e85d7ba0453b8080da573940595de0320200c9ee018b207e5624429780b0504206b943ae0502da049cc810e840644a7b050486f629411057e0e198d338c431044880823146828706142a381521384152848c0d10e8310679289a093011480682c10f4e3387d95f76542ca47148a039cc8290c7130b609e81285a5a14a6294653d015388b8893133a105c24b645b9c6b085430a8a1c843498557224502b18e14be117033a046948d819a02a58a5f02cc05fc0370247248a45744262a4c349aa1564226a45d08a699433207454ac895118ada042c4ac814b0311a6a1487a10ed31206212a5252d4209949129d575a22485560a8c1d24a20d445288a83705a442d992190a7064934b661a4322a65250a991133a9a4544c86a90f234094b4286a5c2c321a60f4c941405a217462ca6510cb295442aca859138290640ec817986d240b50b299f380a2a4c7098c191436285c445c8a21200694109b6087b20e601aa035104a18b461c94396432586434cc22d 0x22565e21800018538ecef1a65cbba7608fffa56533cab5c1a427a9c35c03693324dec935bff3354c0acae8d34eb97119ed0e79bc631a90292ff1d4a7391fb4ccf44837ffcb35187e796021bf4d11affffff8008a8eabd93f1401879d1362cf86f834f611e76c82e40ce19666531967e1a6f34d516f342d0da00877fff877e1a406f7ce7cefc986ffffe000000000368788687974af83599611e70da58735b7ae135edc4614de52c5c98004ac6d6442240c67bbdddc10fffb4000208d044819ed6ef7770490a77000904b0cfee06260000a622240ac143f3bbb828e787ef09049113000630dddeee087ff7bbc002384400019a8cf4432209e807de000125ffbbb7e012c504014800000310ceee00083110000672ef48880027c220000d4abbc000208816d566f0510a08003304444169fecf7780490000052000000c7ffbaaaf0248888097c000148400015e0ffbbfee09e2a2220c43400018c0001180000290f7ee556085311a002b00004200000a4f87f6f8ff857c9a0030000a229ffa00012600008e400000cc2a19c000014c00000000002cc3400019ffcf000008e0ffffec000a624000a7ff6782f3103200000066220000c5deef0891105710000527ffd5be001450400018bfffaf36bc29854411980000310000003399a37c43bc15cb7fc008824facbf05e100368988251000006300000562043b9ffbc16437b33c3d7125f8df94258839785bca62380e9670fd877904e2066ce9b1607742747a0776198c2d5b6c73c8836989fa1b800001c399af5461a9f701643900107ec3d4ee0ed16978107aa34cee9045018e3121efc405dc1d80503e0500fe1bb2a9b6a0f40000001ce969fe86f4ee642de586ce1af000f1039bd293f0dfff8005b4002001bbda89681dd4da3c21ddcbd5a0d7e672218c198de19bff140b7aa007707a231c30c3dfc1ec0c443b96ba10df8c08001c8faf6443901c9faee6e10e06000ac00179dfc0e073e62bd86745690a47b5540372431f10dfdbd90e0ee00100ac2ffaf00ed4b1bad0ec01c0279203ae1e22b41322e1dd6bb9386ff69085a3f47e83fc2fce40dccf201c0efde99a06ba219981b9e07a159fb650b41145e0cfd5004bc3eb3e1bd784f04390000000734ff0cc351fedc00dd002a0c156d0e53be0661ccc978c311dd3d41abdf80019ddce241984cf829d009b00df3697def08b2e00241b91481f707e2818b3e1fe52014d308ffd821ba1ff9f54986ffff98035d7838007353790cc3d00235ce0fcfba8221c96000019a004015ca10ecf61143ff3a83756a36f873ded92d0e4424dc61cea9b33e1dfeff100d4054027400ac009a00557e0ac01ce36230b57efa149b0074f62e9a1cbb4c3630f68f9db087bded3210e6c67114588a0000001b80000006e37a2161bcbf4c29003ff8004a45dec01bda216419fbd9441982d7829fbc905353a7a80760120fe1b80003efd8847f03fe201fee1ffe001173cb8272e99d1073004425927ffc47c5afe0872076ead88a3 (by decide +kernel)
def b13_97_1 := c13_97 228 0x2b2dc0a584d28943e9b600a06ba8ac2bc192952c02f7a06932ac178902fdcc27fc0f9bf85ebf7315b61426984fdf55298171f4061380434dc05cc42d84fbe525ac557d905672490338e518edd84df955f4fd49702527ba13b82755404881806614229805f01f15d0f37962d40413cfe2551e1d7310a6f0fabd5b97694ac288e0e593c814c4306dd2ac1a9069b4a81af7a9606ea2954a92df2215ef2b0b2479785a06420d71f02e5a56163d8315040d7c53b83939a1a86dee64f3fd1035ee406b818345860d181497017aebc0d580a35e8c25742ed51c6c0fb3f95e13e85847ff5fea3d5858931ec445181e10d1998124840c8210321340b95d7cde856751102c113cbaecf4f4639419d814c05674cc6dfd620365549eea5bb3c4b9ca260e5c1839681ba1858398a159039596f060747873343607f0183981560c29551f7600c4159ce26144f07c93d5d4b6984f6d5b91e136bf8159405817b21f2c2c72bae605ea58347160dc0981d526115d86e8460e6289594572e73cd6fe174ee109530bf5525b580317613e5c81620552855763a25d92498179954c1dd4636f5673695283d552860478a640d63155011565939801304061c159c0051273983971601a4980680554ba984ff25ff5a17203a60d18557d8f60c2a184ad8554ba1805e9554a817fe10612925384a6600b6d57d58525b9d538ff5cc3c174aa9514a9d7176761448d80116552975596dd60c261385995c7fc9706a25d4b8d7ecfa5d2829034815d2be958342601a6d80677554800f379418024959ca21449b0564fe1b9db98069a3faaa8fe5406144ac34ccd3cbc25814d939a088fe542203df855c765ce4c957da07babb8328b09bf0c0098b0a258 0xb861948a8c4d5671fe400b3ffc0006b3e2af81c9b6508e2ec165bffa22cf275660004005a001e73a8607d889a213473439885570fbfa59dd9b22620d67fccbaa45d9e028804d6366b7430049411c64639c48470408dbe82f0fcc37fe81c73490ca951758a6f795d95867323c1beca79005e78408da7a9e13e3642964e600aec05838c4c1c78430e0a544dc2c7792d2b49e828f813a814138744a7f3f3999c20100371c6e39d8b4b7831f4bccdeb966c8630fd9c9c7fc003803ffc00da384982e38971cd630d49974ab234c3b87ce7f96fd570a1d7f313433233c4c6f02a36a1ef456d1bfedff181200e006f5c4c488dd5606a3acf00ffff78a8615ea0000000000073881b7d13ac495e734097ffebfe7f80e2c26d3d3995fd33b40ecf9d8c8d099d63d0e54a4f40de6f573038d13be6e29dc2f9a429c6902d9cdf600d3d1ff4006f1044b477e89cdb4f3113dbbc7d14eb37c05af1fcb48b2e71fcc87584443ca368aa7f8d08efc79b60808ffeff17811ce3d67a99ce6298e4024237bb55ad1cefd73fbc2ee856cea3dc00000000000e6ba910411ce9b7275010008feff60036d6310326d5e018de0ec21bdb0360c6fd1003bfff00037b0f04e3bde13135d75e836ea599c639da2ede6a8b3a9d1d465db65b223a3583cc27bdb14591951b44358bfd400bfcdbc37b8880000b6fe1f022ea00006d1a018caa114a636a1e27e9f06569f9d4946d0d7247f24dbb6097583398a86d6cd0aa7168de7d3aaca74d52589c0939f18b77fc300f1b1d787f7fff24dcbafa42b22ef473e37d9c8838723e828dea11eb5689ad1a8e78b7903cfb8dd74e7423ecb3a97fc650fb8fec5366dece32eec3d26cb30a6d4546bb981b54de738fb3e81c5186c6b09b02b71fd14f36acabf51944d5669d363f2892b53567394c168b05f1729be1be974fa0e8d9ac7ee306e87c088dac68d7c970159e6da49d5960a5d5f23ae24fa97ec0743c9d56458174669be4db6c55a0eb606c0d6854edaaf810187aafc8a5118f33496abb0e433d9c35d6f295b9b6e5e693ea5fb00fef2632b00ad07f4138d3f5b50885300fc6df56ea0b6e12506b522be9239b60c27837b05481ffb9c4faf7e936c9898d6146a2eac7ce338cdaf121e880331b77ffffffff8789acfffffffffffb038e0cb3fff41df2695b385c6e9888273aa6a3d873cbcf28de25787dde1a85d05d8a07b787c88e34ca1bc86b83b18e60158985886ad5475104117904ed9ed3aaf4b68b7765de439a13136cde0c061011de1cf226e9f3a99b65ddb312ca3597aa687761df6697ffffffffffe81bd191bca457b2ccafe8f4c711b16837e02ccfb8fa60bffc000000000006d667ef0beb7a9936960027fe181b4cdf7bd586b574b3c37a1ffff4000000039da24a6c33bab84713eb9f0f50b24635d3fe820784029bd94089f051fb8ca53a3dbb52a4b33f6b170912a56d4dfe6fff0d3b2044d62f15e757b27fc37d7d6932be8ef34715f68ec0edd22b473c11a39dd60a0583ade8c5b2c70beb27142626d9bc180c35f2121de347c9a478ca98666e0961cd9677da801d5d10ea8ec2c9136d0bc1c4491274d8b16c86fb6ed85274e9386bf89e9c36497a20e222655e21877e1a525d6b1e5cee2138df20000000000071a87f2080cf838ce3f5ff6f3f90603e75dff700b870d9713ad2653a932badc6717def3bbb664121bd1415abeefa030d5f1cf21f03f09b530be3d78ce12cdb180a1ae0a4d73a7550464fb180bc331dffb151f1de32cd1cc043bbbc43ffc038c446b8532a7ed739eaf5754a810a135c400443ec3f7fcdec8e39f86212086d7ffffffffffe81bff5597a287e1006f1bd29ea199665ce3e8a125a6201db8e610732f0ce601cd7faf4a64780da037ffff0000000000df0ed6f0b4895f26d622659ea32d81ce20282c4db3f7b01c575b14a4f822e26fd07fb00187c439bff8003807ffc00da75618072d2994d7c9f5fffbd432ff6e465dd0af4bf811f868e4afc338695796a0000319f11cbfb339040dfbd5343bb0efc3389650f5f709b31d7c848598eff269335ef36686e9c6bbbae9ae12736636f6168648e5d7c3587777888000061dea9a1dd877e19c3bbbc4400003084f70f88690911b6cc884d30a85134e3ec7bfbfed420deb6343a1f1150d37a778bbb2472ee59d4400f0ffff0ebc38f7fc9e0001e288711c8ec3e3fff3f8e3e2275828443ee6deec327e7d9c666bfa21db030a8790e37533ccc3388ecd62b50c116dac2fffdafffe800040de916e71690efd9a62f08850301048da29180848feede9c5cfd400002003638c8b03405beba14de131f7af57754f9c596f9a951605a34f34b7ab544fd31b69288634967ca34ac15e65b19de40dfd9ff817c0be84d7bf005eff8f4f09c54fffb000efb0f1cd04de938dab313e77d3ea83005f00c83af60ac5ffd07fbc1d48657774883e186fa98245bc60137d3a (by decide +kernel)
theorem h13_97 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_97 := grow level14 (merge b13_97_0 b13_97_1)
abbrev t13_98 : Nat := 0x117034c01c308331c20043c0c3003c012c00883188016081608
abbrev c13_98 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_98 hosts14
def b13_98_0 := c13_98 103 0x40cfe584fd8600c41805e95d2ab17cab6605e650340b40d051720335c7d0184fec613ef8fd0d6605eb17cad061447101db940c8897cad13f9508f044b607f017cde87ba3ba548b005b6be9a4bf91c077b9035f140d2d901cc640d045033d6205fb9ee3eec9287975dafa62880ab21f9102abe9faee4749081aa414f487447a1c0ea2dffe0439ee0ec52094bf00ed9a81c7de0d42084ad0d33980a2035067c8918c420db720106b8086700c8114a31314138c215930b0135869c05180cb0674cc0c6855cc32504a3f884d38821e8d804f311820704c22c645248a0994412c0352c2ac85498a823505220b041c096818806b45df10 0x1304fc912426d8b3aee3fb91ec142894ee7ae0b9415d077a1e719a1c301e80bc83ce9baf7643640c88ef721fb7fd68020475c08b4bfdb930cc1df7ffd032d00079ae01ce22e58f40e9cdc7e398be9e1b711efbb27b876206c6758f62d53acd64473ab6b43789cd95347bfffff807e00001bca91e1e2375ad4ceadff8e2818a9d4275b3d87c9a881d9c8f3c0000000000003787fff40bf000007177d442ac98f32a73f2587b67688e36733f34c000c00be6bdd6f006e529afd3a84e43fe46b593d0eff35b34e4922748e6000025f7ffe006df3045ce3602f843ae9ff74002d78a21d7dcae6a1d9473b9cf800000000001e6f10f51d7a1ee97e1f0ef0c49fef09cef166ad42e76dbc772c0013eb4c0000e2f5de3921a47ba21e46e1f347db03e003ce46d85e982bc5da7946fff35a2948c4cf20765ded541684475ffff807fe000036ef878708492801b4a131070a0bc9de3ce23421ad12313baeea3fe0000124000014dd32100008e599e000105087bb2fc028ffe00141009e200000c433bb80020c4400019cbc33320009e02259de0001643eb4000024a1217f5def059ffbc1ffda415e222a00ce6ffde9100057102210bede0b21c774e41bab2f953fec01d8801d0b785aff0620e2897d0d7ffe8006a29c24bd106dc0ac6b08bf60a203445fab054c0fde7a708a08a59a5d0c3d003c2ea50a1ca310d9407efec639877b22aeb21fcd891ab211430ff8007abb0041076000000077f639cc354138c68726c6a1866002700454d88b80ef9c03bc43f1653006369698067fc3e634623cd3e095b8d708374f1685200084780000067e7c7074445e2b2f0be8040c0376389421ada56c419c87fe686e05a916aca3 (by decide +kernel)
theorem h13_98 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_98 := growS level14 (certifyS [(16,0xcba9876543201),(0xa9b76584,0xc79a4b5683210)] 1 b13_98_0)
abbrev t13_99 : Nat := 0x155034c00c308331822043c1c2003c0128008831882070c1608
abbrev c13_99 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_99 hosts14
def b13_99_0 := c13_99 115 0x1805ef5d4b2180131600c41752e3525ac584d705529817310a55f64184d606129197cde85c80e959c3e60cefd812485525b5802db5cc3c184a495659398513c613d418452640b045811e77f2bf51f76a83554ba1805e9613c717fd6860cf61eaaf09e8cc02f82e6216c184c2ed52ac0900300260bde222ede58ad8882bddf2ad0f00b6e3024ffc03e4001c37b81306630920a94699910104628d0443a0c419e4034160c2853133738d4309105181a18a41b850020ff8614b6455c821224d20b6214e42998633096a18c4a2854e8995530b024844348825119020811003c156220e4450ca919494290a406f88083227040cc80f7118a00e542c901d84d259244a784034a25ccc39a81d 0x7407cb250a5e59affffffffffff8038cc892fed04450b8ee87e56817fc3c187585da1e7b3a6e20e2d350ceaf568af475b8fd6241d92a620f34d68fbfc7208413b82817c723e2115a79edb9840f6f5e8ce395cfcaca49805a3bda270f674036d471e7cc0ae7e6814c0f30c173df8044c8d63cfa3081fee9e37e39583887a1b32c79ce0fff3fabbac40f2243fbc01042800e600609c440017037bfe800edbfd240de0000000000000075f865badcc8a9b8e3356c973e3c8d373b84d815b8fe8a79b4ea925a924ebb6e3cab6d2b6d8a2491b7173af03fed13d9cfdcbf101753434ceb22080246dd8e033bbe200d08ff1fc039ffff000003fc00dfd6f43b8cffbbfce6000013fdffec00e6a6aff818c239f8755d3fe820784029bf8e02c4a154b3f277110642f0965be0e260b7be8a57ff41c7dbfffea40001400e27fff20007ff0003b801a3d59a402a80ef64a7b1d66fc3ec9e59afc65b485437b77221120634000000087fdbbe001048840018b2076ef77051fbbc0004413e200000ce6769110004f1030bedde0a3343c43c0002bc0048844825b1a0565e770598000003311000062ef778448882b8868ee87ef0592dff002209210000067000005643ffd7be001642f851887be25f40f2ee10ffa5a7fa1cb26376387f738c44e423c7b7ba21dc787f8317fe800335006000ddb016f443f5d880b0df41326e1cbaddc9c390240fc41eeeb900c390905e1072707d8561d35c10e78b40fc37d4874103b4deb95073f66084002b807a08afb86f336734353fd009fcc0c27df133c2e11f32e79ac3f84671c33f731c8638312540e6cb86f9808a259df5a2238007ca787fa8036cd3b830e5925a149ec5a34390013000a9d0118039701040331c975e61ed52205c1de642e0ed117808a801c826eb48393ec0230c9bf84789216c52a8ea3 (by decide +kernel)
theorem h13_99 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_99 := growS level14 (certifyS [(0xc7a683b150,0x71693ca0482b5)] 1 b13_99_0)
abbrev t13_100 : Nat := 0x5502cc01c30833043c0c301c2003c0138009031902060c1608
abbrev c13_100 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_100 hosts14
def b13_100_0 := c13_100 110 0x41ac820495184a35514aa5839222005048013e5d4cb97537e5c1a917e74840d265033f72067b071b88613d1970653608d798512b409af900d0e4034806cec05f9d29fcacf68f2c26af9f9b223f88d9dd566c26b8306824b8325b079f83d5f71fa218b82d4a06bde81af8afce9681ac628a5407e719bf55e135817e98260f3b17528b5c19457ec5a60d04d7537c5d4c7101dd41ed1d8f372b1c6a61834235fb14583410608d358234b48853911628439b305d1121611285d11007a6f40e3f805522c06dfd00a694403c701a4f810c5067c485808b50547428e8938c272846c4cc4918d3f015e228c55883307a46c281ad295216a4e4a85a588d251a4a2c9455294a5194216c02d683210e424c82bd 0x66840d396768cdcea9c9fa0e7d09dae758b54847b40c82e1dd79ea65959789353c800000000000001d607f6f0f9f8811ad1f8038f06077f1cf69d5a59d37af013c92c45432d5fba3079cbc15df0fcf1f93afec22dbc1d3e6471e00002bdffffffe2b4b46b716509f55d5c0767b54eef708b13f7273041b8d0fb08403cf396484c2230b96e9e5c301337d6bfd133ce170029444159c2790043bbbc43c40f3af0003f4071de73d52b7379f3e78e56e4d9e71d7b050be9bf9e9bd00110efafeff34c0bf3f07df60f8dea38f42be90de1a724a36f6a0c9d10ebde1dd267e7ad80e67498998493792275800000000007879de0f7e1238df0426fa2d6ad0ceda26a3ac0e7174f921648df832cccd4600001c6b7ea762cfda6238aeede35464ba0cdfc1601fe01f55a8591c44767b5aafc89883c88c88ef750ef4743de2b310c57d05c61d4097e7ceec8f389cd5fd8b34691335389280e145c0fb32ceffe02025b10eda37d27e24c181c01a0ee02d8e53bc2be9a677eb66454b6043895ec11aed09026902b53a2a748cf36fc955f7b78c6bcde829f767f0bd6703bba8fce5139b9933998e82e106967fe9d4b3332d473ccfd1cc3fff800000000dba499ef571307073b8015ebf1ccf2ee4797f5888877a80007304003fbfbf03cd324511c4e32137ee730c84000239f77800041431cccbf00a2226000c77767f837ffa22282213e6699980004fa2ac4ccdf853132005220000a7fffe65d804f999a80330007ffffff85bddddbd22220b3f3c0017c400119702ea28037cbe92ee1b921249f3c14f4e640784117df0524569627a2380000006f006085aa904e87b8008056516faa07776c02b7c450abd0d2c11da4bbb543f128f1383bd1c73728228009800815f87fbf07400e761975d708a000087adf05b0ec2887d307a0b98641823ff000957874c837b85c12f080c5ee117030010cc1fc73bc847e6a62107208ead646a3 (by decide +kernel)
theorem h13_100 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_100 := growS level14 (certifyS [(0xba983120,0xcab8976541032),(0xa9b87564,0xc89ab54763210),(0xb953427160,0xc9ab810325476)] 1 b13_100_0)
abbrev t13_101 : Nat := 0x905124800c308331032043c0c3403c003c0088310c2070c1608
abbrev c13_101 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_101 hosts14
def b13_101_0 := c13_101 240 0x296c08c288e0dbf10bff0528d89080d703787ad4040b9cf35f4dfd848015ff8251c966311f3d4b65220652947a88514a9d202a8441218bb40c2062a1436301f2eb47ce9e39419d552904b4758812f65f2ba4189b09f54c27cca3f94ac0ec9309024b36232ff6629717a8e58a09e5f01dd131ec45817e01804d1803b960c4e91fc4e204be472c681cc868bc7f05cc2c01ddb06da2ace492b2dc040bcea8fa8ca417c303584c0345a6a49cc0349270a7e8fe2a30070c8177e3095b4aa9740f8c2c7a2e99923b2394c91020407a72f1934c897df1c95d3136054adc71cc79c732bc567289769fe520c496face5972c0ed6307384c03382c720894f9e2420708df1d21af3889aad20d32a84e6b8b3f0e2e39d8d4cce3504d1ba62432e2e8535385d1728373340697e1907d00d9fe9801484330305fc4409860813066419650595cc0327b981d441fabd860712a80b1064b6ef050525b79336809c28964210ca5f6330889c3388231884990833132a0a1067a34105828705284c95358784e11d0224751862429fc021927220a461e48389878a0e1612c82a945118a13158324867a049419660ae904c2494496292c515ca0dce3aa03c887890a86123825505539e4b06644454079c64c2c585e69ba1134a25510a1406e8d0cc81292312678d340898057c12e4245388b6113a3130707dc015c00a4840a5a25501704264802d39c0a001c9029804a89a50b4896912caa54462086510aa2a16442ed25190b315a4534934906d219968a2934584e3054501281f5126a2d5451a8335 0x6c67953167647b8eae89b5f2fa2ad7e753fff7ec1688000e2714bf314e7634ce6e793b63b9559953ba680f6180275e89d6c5fc27a000285e77ffffe200000000735fb0000000508368886e9c43cf0f639dd80029d6886fc9d465ae16195f6660ebfb00168010000d7e87fe97ff001cd6913f0c74456704e715e9de33c461849e4c6ab659ff6c366f9b6a4d30049e636ca36986ea149fa0efa6c2bd0af530b875eda04f9dbc14529dcbd45a306624c31ce84fa69eac371f38b26f5d3ee6de4139cab5283eb525d4dedaa42be1ef6d1675ba050b01e086fce3f17a55a837f5b37eca8ab7885da435beb5bca632c0ae1d5ffffffa0000006f8605a160095ea6b0edf4bdffed430e3c572d00005af337c4c2bc8e4a73599d4004fca7af53506fa5846dea861c1873e77798985c5a6e3abfffff3f100000de9110d131934924757dadcb9a4582f23ad5cf596792bce1b53c97e80003b6cdb7f808470c001a6d1df552410c21007304d935dd90af563a8000c081cf4000713ffffec03c0000e3c166bc187e0f937cf52c33135a8049d52fbf2c108bff8da10a2257953e006db5933518bc58551dd98fbc0620580938af15c072490d630efc00000077150360bbddbd213bca86afc108893b4eed0000001f8f4800c4b76065cefaddadf21ed0ec63bef145e9c1332bc398875d0b1f666a21d400000000000000ebcd77468b36dc33d7801430db44acdf836bc934fa9cb8e72cf8a84edb0b19c4693ef11c55deacebed3cabbaef0eae753300861fa9fe163afffffffffff2dd001f021dfff319598605699ea5a39d4cf3f52cc2b4c71ffffffffffe5b2f221de004f0636c3bbfa05fff440716c6817e802af01bff57fffffd8051acd9fde220030f138f1f060fdda00235c383e7b0c57ff8df7e4ffc279d400475000000000000003ac73ef100005af839c8b80effffa50839dd1fc400016be0de70f4b4e51b5c8a752b04fa97a11ec8e240def1b30d20c275b3ce3ce182ef32e3ffe0000087bff3b7c023a24200b403f5dbe012c00000af7ff702fe81c6000213c4073fffc24ffef5e778490003211037bde085c68a9a1984f11fe99cce0a22a2440c5121005b0e99ccf0862a2620c4347babb3c28a8878290000006220443ffbc188a7ef800005100000062200000c43dfbb558214c04443ec2088055dd6802209057448401680ecf6f804907ff70332fdf0012093b4000000027e21f42ddf00afc4377a1da14444000000028928888310fff7de0005300000062219e0a4000000cc444c418bbacbd22120af10000100863f00006600008400001487fffbbc00156668ede866857300100010922000000000164000000010c2a2200cc381d53143465f8f5ec2084367f2f4072007087ef8485b817fffe42dc0b2ed03b03bc24dbae0fdf06c883701d7fe7f837030b110dc9cfaf00edae199987b49f26707702e2accc45e545b0873ffc402dd89f10bde01c14d5934686f487fe7077f11710352b241a1a80e3ffbd20e65c58b81cc8eb6906f92d0041b9600dc010029bb3c09d007a00cc000002f4bfe9803bfc43c40deb4a1fd0ed78d1f86b87b8817f0019a00aff800957858148002f8001000e46d42c40ed8a74a7188b2cffd8d1064433641ce0021686fda75468445773ecac0893e6b60c3522e3da1a9d1c2619f6527d0d57634e01ca000d8ddeb621de10a4f0d4b7840037fc104c33dfedf43304e64e8211c0001f39ddef873826025c366b081eb875c183988f6852000bafc180039eb4012afba985fd4f3070e4aa7d0307bf433cc35798305381706d16303d1fbe710dd00008efd06e7708a0000017b8782819d8f2570397f0e7103b1c1cc11e11ea1df906b00064076ead08a4 (by decide +kernel)
def b13_101_1 := c13_101 21 0x306dd65b4d8b09eecc103130a0d2c1b7496d2c0c1cd923d71ec25688e58d6c284630a106a31de992964a183f103120c256923f8ae8f18230a13a 0x6a684086b0267ccea7af80028008001c71a80efaffe8f3389cf4254c44739271d61d5e7fde4a9c73006b87058f087f1dc3f91e00000707389ca38cfb341c97ceeb6c52d62e9f0c0e6397c0ac6c68379c5a51c09c1b9650cea008fffe0eefff9c4b1da00fde0a7b13cd7b16f80045231b7f80ffa5fff00038f86f686fa6632f39c7a437244c6a7339bfffff412c0000de7b1910c5e645013b843810a2ee39b39d57bd14986753a2c040 (by decide +kernel)
theorem h13_101 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_101 := growS level14 (certifyS [(84,0xcba9876453210)] 1 (merge b13_101_0 b13_101_1))
abbrev t13_102 : Nat := 0x915124800c308331022043c0c3403c012c0088310c2070c1608
abbrev c13_102 := certify 9 P 0xf81f03e07c0f81f0167 13 t13_102 hosts14
def b13_102_0 := c13_102 135 0x181d926075297fd67600c65836e9607f01805ce5d4b21551ee5cda1d1eaed545c7984f7f6076b18397040b96584770406b817caec70c4ab4b4aed3f8ab4d8a06b188e4aeb787b9a1a92ebd768ba9e5f3849d6144717cb185f432984f974ac0118512c4abef12d19439419d7d37f547e7d035f15babbb541b5c7df4e69202a8407745805e9605e653524e6144ace682260530184ffb6074c10338e605484f4efe4b894d839714ae7110694436ede0593a8170b5448f3006a1890a70ce3109111419e56d6806494a92d30f22082c14042d11c920b14155229a7d2c0a1914623c126a249169b9c647068a0ba116927104494890059122c2cf008e4812d025525488aa15094a08d4244d06980ca3204ea12428a611cc420845704a2054506980f380a2035c00cc56904ca07940b6c191806a06d449a8b95 0x16d4f9497dd76c9cf32ba7d0575401fb3bf076145d5016ccf075a1fe0840f9a489a058163c300a77aefc41da3edfde7351daffc40a1bace23000bffa184601c6509bfe3b5fbc553cda2e74e2aea0d01d53a887cc375c5c4eac37ce1792cfcfce752cac853352c9a5475830b77f046e771c1c021ce19d6627bc13ebe53fffecd3c54fbef4aab665d87b1d8cdf8a79bd819fe1fe7fa66745abfb7b5fd79c9dda2c173e978839c3cae97460b4141b19d76cbf824d53ff4da152575e04e2c9a3bbbe900163fbc018ef0027fd78884f79c75bb602c21dcc22772aa902af063b571dd032cf4d3a80801cfc803db7ab04481cecfbf10111f8467ca0a01e97100fc3aa3b807801bf88cfd2aac0513f4c33f7bdcf85797f38de0843fd3778c008e7eff80591067ff1c728e55273993db1cdffffa003c00006fb9b14f04b22d0873b3ce4374f50039be6b6403c2125d4dabb4d62c5bf6128e6178a78677f23bd1e7ff73ff8008c0cb09aa35c1a6616ce6496b42bddbe0253ba9268cd88b45df8ee52a47aeb130b66756c53e0f20b414e73c012a002c0bae0e3005abffa700a41c6bdad3b14b74400ea10a2257953e006dbcead74321e02d1dcae077b155485938bca2021e0040d4e797899e7df9466cd279f155eb102baca7d3f46443ae854ba8f3cea4861b32e18ce7ae48af6fc6931f759900000004be81e3ffde13c4077fffc24e787ef0904900ee112100a21b9dfe1fe01642a61fffdc14c87ff36f0002c888678310009883377bb9c644415c48000000002c9808eb30087cbe000bb3f53a03900007fee01f3c1336b3fec3b40042301ec9367743f83f1ff70fd2d14fc0ef4bac10370b43bf03b6dbded2822b688a201de7db3006f45f50507780000007725ad841b95a6df20f5c8fc921cfc383fe827816cffcac0e72b8d3c3700007f221823ec47300d030dc0013e583fecdd30b0ffcfa3cc3761939cc3b581e052db970751126fce5130ef7fb7d0ce1a01e0c3ffc7bcc2a22d58b2d86f7fc8056000370bed0a60006c0017627cd8073f7b1856000bc3bb4298000ed2fdb000f68da2c607ad767fa877aa55c01bd94bf18a115ccb830cec8810437eb949c03b1b219d2011c0b0d72e8a4 (by decide +kernel)
theorem h13_102 : Good 17 9 P 0xf81f03e07c0f81f0167 13 t13_102 := grow level14 b13_102_0
def hosts13 : List Nat := [t13_0,t13_1,t13_2,t13_3,t13_4,t13_5,t13_6,t13_7,t13_8,t13_9,t13_10,t13_11,t13_12,t13_13,t13_14,t13_15,t13_16,t13_17,t13_18,t13_19,t13_20,t13_21,t13_22,t13_23,t13_24,t13_25,t13_26,t13_27,t13_28,t13_29,t13_30,t13_31,t13_32,t13_33,t13_34,t13_35,t13_36,t13_37,t13_38,t13_39,t13_40,t13_41,t13_42,t13_43,t13_44,t13_45,t13_46,t13_47,t13_48,t13_49,t13_50,t13_51,t13_52,t13_53,t13_54,t13_55,t13_56,t13_57,t13_58,t13_59,t13_60,t13_61,t13_62,t13_63,t13_64,t13_65,t13_66,t13_67,t13_68,t13_69,t13_70,t13_71,t13_72,t13_73,t13_74,t13_75,t13_76,t13_77,t13_78,t13_79,t13_80,t13_81,t13_82,t13_83,t13_84,t13_85,t13_86,t13_87,t13_88,t13_89,t13_90,t13_91,t13_92,t13_93,t13_94,t13_95,t13_96,t13_97,t13_98,t13_99,t13_100,t13_101,t13_102]
theorem level13 : ∀ h∈hosts13, Good 17 9 P 0xf81f03e07c0f81f0167 13 h := by
  intro h hh
  simp only [hosts13,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h13_62
  · exact h13_63
  · exact h13_64
  · exact h13_65
  · exact h13_66
  · exact h13_67
  · exact h13_68
  · exact h13_69
  · exact h13_70
  · exact h13_71
  · exact h13_72
  · exact h13_73
  · exact h13_74
  · exact h13_75
  · exact h13_76
  · exact h13_77
  · exact h13_78
  · exact h13_79
  · exact h13_80
  · exact h13_81
  · exact h13_82
  · exact h13_83
  · exact h13_84
  · exact h13_85
  · exact h13_86
  · exact h13_87
  · exact h13_88
  · exact h13_89
  · exact h13_90
  · exact h13_91
  · exact h13_92
  · exact h13_93
  · exact h13_94
  · exact h13_95
  · exact h13_96
  · exact h13_97
  · exact h13_98
  · exact h13_99
  · exact h13_100
  · exact h13_101
  · exact h13_102

abbrev t12_0 : Nat := 0xc300c3003f003f0c3c0c3c03c003c003c003c00f000f00
abbrev c12_0 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_0 hosts13
def b12_0_0 := c12_0 11 0x7ff51401153c033c0cc0510370cf44d447101dc735 0x140000000000000e3321eb8540da732e62220000000a7111599ddde0b622a000000016439b7acfd52e5f0c5623e5092dd2950076572582d213a63a611c062cb0e8a4 (by decide +kernel)
theorem h12_0 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_0 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(186,0xab9876543210),(152,0xba8976543210),(16,0xba9876543201),(118,0xba9867543210),(0x9786b1a0,0x1076985432ba)] 2 b12_0_0)
abbrev t12_1 : Nat := 0x4700c3003f003f043c0c3803c003c003c00b800f000f00
abbrev c12_1 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_1 hosts13
def b12_1_0 := c12_1 94 0x545ad2f3fb1fe55cabdfa55f4e38c6198d3d055606501551550817a044d9d727f99f3fcd28a4588a9c70545a53ff809c6e70e31887ff0938dc51ffc28e3702718b22afa30333b0e36728022a400f11fd9fc8cf1e8023031a441ffd44c69b2718a93fe49a003bc199367ff5740113bc03754725c063ea203c0cb2b5004198152d40347812010694142022a5aa3035e7a50ea3687409a5c4ae98b84a86fe1b6907d689b706f539446d11d46e145843a6009082843cc4f18b94c7119c64653196e3189c643530d55251d9473588d463d03ff01540341e1 0x3807fbc7ff8440d780000000000000e61e0001e021c1e6d477fec0834bf4d2b0c121fde1e4337af4fd2ffff6a0359f0f0a01efc0035a44000d251ccd3596efffcaefccccdf07802ffffa001a58e5ddcf3337be38d8591186669a19b533fcbb43fecc3483fc00002bc488dff6c00934bc0b8d755649fbbc3c946de8dbc260001546b1a005d08886019cddddf4fffb4034c7710a87781801b4680174243f7e67b97fe8bdbc0826b3d377790fbab8d2763e379bc2a46551249e5dc40ac6b688bcbf43ce8836db2ff31fd43ce35b0b2221beee5435ffff0007bc03ccf4c499d24856b4d61ffde13bfec4c791b784bffea4cd6f7fe7f1777801a54200603a222006f1a005d11185e19cfeff0fffeb510da7400c17788800d6dc9af67ffaab1a63d6566999cb31ac1ff60421a20067e003fc001e0063753b05abf5b10b6879c00001166990000047444cccf000a3330ccc400278996677778299ffffe777851bbe21fe4613c41dddbba12d444b33319857c7780003b10d7110000a200271dde001644302ccd000ab38473343342b920800000005900000000000b3ae3c3bbcbce5dfbe002002280f10f0393b3a9dce04b0d5ec1683c9fd06e0f32ea3623abfe9f61d8003c831fff0e0bf802bffc482da5be02bfa80f862b94425e00a80080292b0c48624d296f0e40041f0967a787200008413e8e71047d5e81e83bd602e1072000085a38e4d03f6d34bf43b014b2cb311d7c090037feffff6022e98ef2639157777803751111007200000003d950c8419e (by decide +kernel)
theorem h12_1 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_1 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(16,0xba9876543201),(152,0xba8976543210)] 2 b12_1_0)
abbrev t12_2 : Nat := 0x4f00c3003f003f043c0c3003c003c00b800b800f000f00
abbrev c12_2 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_2 hosts13
def b12_2_0 := c12_2 78 0x2a2bb957c60abe1e55f462af8a957d80f590e7ac8f3da8d1ec8e4f5f2c7afb03d9209fe1fca8b7e7f9723fcb5151694ffe027ff1b3ff8e1c6310abc44556db3ff909fda64ffe487eb863fb489ffc61003e8801fd400ec9ff1e1003f47fc79400839c62a4ff9207f4083fe49a007c4ea3327407f5c0646d421f2491e060e3ba152ba192c801d1b89008a96a8c0d0695b0f4e38f5147ec47db8c474ac83388aea1d4e630d5515315465588d43ef137464d00fc800886225d03fc1c1 0x100000000000001bd0effb00f2efe34ec00017bc34bc4de81ffd647b800653e000bb8444063c21ffffffffe26b0000000000000368000000000000071521ddb0f02eef36ade224f0fd1113580000000000000dea43bb61e243d86dade224f0ede1436c1bf9de443a18693e40621bbc5e86b8cbf329407378d33fc4b5493c5bc6df9dbb16cc00886b00000000000001bc0000000000000db1efe7621fe671a6b012c0ddbd881ac2d7fb80043bc1ac06de220000aa34ff0078017fe819700ff87fe80181ac00000000000006f312274b06fbc32ff02cffeff111973435fad464888da00000000000006dfffe0007800799e0001fff87ff89ac43fbbc52ffbc34bbc0443ad004435ffff000000000ce3000fa21de0033ce80182ef11001b641fcac440cdc349be0353bbf32435887f778a61d786908766cfd0b6216b000000633488000023a21dde80005110000063334ccc0002788897777e01541dddfdc10f777ff7904708880033533488886015c44923bbc002c8860599a00156668e99977857114ffaeeef0b21cff6482a9b2ffa6c28c711767887a1ce88a840d54eeaf61cc041fc19b5f60219984771839ffb5f01a8b471c9208eda617e0760020fab8bb0c39eb19fe8022fc0004039e9e8f6873b0a44c356009e01a82a0dd0d74cda91b48b00000003d950c8419e (by decide +kernel)
theorem h12_2 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_2 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(16,0xba9876543201),(152,0xba8976543210),(0xb7a65140,0x7698ba103254)] 1 b12_2_0)
abbrev t12_3 : Nat := 0xc10043003f003f083e0c3c03c003c003c003c007800f00
abbrev c12_3 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_3 hosts13
def b12_3_0 := c12_3 20 0x6671bc03780cf038805101833f0cb30c613111c607301ec07709c443948d54354026005 0x434bd892f0c5e65cc44400000028888800000051ddde00000015c44440000002ca95d0d2ccf84be58027d83d0aff1771892809c1c3594b27e43b5a0ee0332c12c16fff00950006d580d841cea59170d458fc85b09671f059251111106ad50c8419f (by decide +kernel)
theorem h12_3 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_3 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(152,0xba8976543210)] 2 b12_3_0)
abbrev t12_4 : Nat := 0x5f00c3003f003f043c0c2003c00b800b800b800f000f00
abbrev c12_4 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_4 hosts13
def b12_4_0 := c12_4 60 0x18d220abce655f5d3d7cb153574f5f6054e473fe14200560ff8f0801523fe3c9ff240fe810633e63fe499fcfb8e35527fc7531a00bc03b80cf032d50f038ee92013204b54a9080c92a0f58762110ef38c553112d4c7143ce07113c417b09c447503de4358a5469530d463550d62350f3c49d00f770086b068d307461d4034181 0x7861e3c98000006fe1ffe00196ef19c00dddf6a1d22238ff60f9f87196f1b4027c181e21a3e6fb22220b4de2d036fef0010efbb910dffffc0000000033e0002000078001b7fff7fffe3e1e67800080001c1e26b0000000000f001bff803c0000b40ca01fb0ffeef3033c000400010e003584c489d29bc6f0df1decf2ddd245de5163868ef90328fff7000708003580588f005483eeb988800000049088800000053a32ccd66f053fbe441e2413d555222208057f00000072653bde00127ee39088004f72bcc04b2d997f5a073a388a1def0a5400bfa1c862808fe88ecf7b017ecbb6d86e00c4d0c7e77f05a0000f80103fadc120c500008ff7f805beaa0fd82e5a4391b3d664511dc6dc0afffbbbc3700107eb74c82f89667863f2e5101045f80f8526570856d43825e085fa1abfbbbbc3900107f6dd909348a00000003d950c8419e (by decide +kernel)
theorem h12_4 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_4 := growS level13 (certifyS [(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(152,0xba8976543210)] 2 b12_4_0)
abbrev t12_5 : Nat := 0x850043003f003f083a043c03c003c003c00b4007800f00
abbrev c12_5 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_5 hosts13
def b12_5_0 := c12_5 48 0xbcfec7b5604011420078900486800ef0667606ce48c69b262c4e065d41ffda900484802270664d8a5c50fecfef00de033c0c1a3c00d2824405e85bcf3d2e7548d3a1bb0e31c34d944b8879b28b001e10e96c073cd107b11a5465319456570a522950e4c3914e40ff338500d 0x1bfb3ffd3783904e2c000000000000075fffe000f780019d80007ffc220006ffffe0000000019d1f000ef21de0038de492776f0bf31b686db62243d0346f03fffc000000f36ebc1d9fef0c9b1b7f1f80dffff1f3486ff7900007099511f4c000022ecda7ffd800f78001a4400162003be5f07fd90fff8717e54b168b478dfb48888000000511110000000a2332cccce68555119eaac6615c4435c440002c892a44466685904400000026900000000005900000000000b3ae7bb7bcbce5d3c01a5d684b06940a0dc3225849847a79a82b0e53416feee04f6e00250e5a003b6827c438003500007c0081f15fceffe11d80b8306ba7ed7d0760000f80103efa0c1c3592555666837555333072950c8419f (by decide +kernel)
theorem h12_5 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_5 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(152,0xba8976543210),(0xba7621,0xab9867543120)] 2 b12_5_0)
abbrev t12_6 : Nat := 0xc700c7003f003f0c380c3803c003c003c00f000f000f00
abbrev c12_6 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_6 hosts13
def b12_6_0 := c12_6 24 0x718b138c649c6330e64a47326d399351ffc24ffe147ff57401181d0d3c781863e606883a980834ad9d250f6d12d11b40ff4074361 0x100000000000003680000000000001b40000000000000db000000000000037ff00078000f7997c03ffe1fffc226f00000000000001bc00000000000006f000000000000036ae43d7923db4e65d43bc44000014f9994668000577760003311400062199a66600016444563bbbbc2c9845f092dd94bff2b3b73b1243878708847170f7063a76c44964500000003b78000003bd90c8419e (by decide +kernel)
theorem h12_6 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_6 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(186,0xab9876543210),(118,0xba9867543210),(152,0xba8976543210),(0xb7a6524130,0x7698ba210543)] 2 b12_6_0)
abbrev t12_7 : Nat := 0x8d0043003f003f0832043c03c003c00b400b4007800f00
abbrev c12_7 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_7 hosts13
def b12_7_0 := c12_7 82 0x1eb23cf650e5e7c03d91c9ed57cf6ac0801f4401141eb354ffed280243400eb9c6e68c47bc5e7a538dbf9ff264c672a7ff18385431c6d2cc5842802423ffb518d220ffe36712c9315971c2a3cfe81e7ff4f400f89ffc70c69467f972311e19fda64c57fa7f9b73fb6f9fe6e0c58307f6913c0647e582397a0fa910f0314ffb03a5a01a4e00e31a880510106953038f201a56c46d541f25238327a29d821e08d8a3688cb262a8caaa3c8ec2f857133c4c3918e47617891b886a1e04658640ff39c500d 0x1000000000000036c0000000000000dffffc402fbd2bffc0003bfd0433580000000000001b600000000000001cc0000000000000da80000377fffd79c43de01020002826f7807fffffff8f9bc3ffbc030ddf134f4100feb848c2cde6eef2780156a1a5f2d48a4e61bc9ac754fb98cca08cb36c93cbb77898d7fefd000000003381ff7e1f97671960081ff7160f91ac9436b88c3f7b8dbd641c37822c2655800a7fe1ffe26bfdfe020003fc63103eefcc37044d2fffd203edd2baf625c13fc0823587ff7c87ffb1767f757ef10f598ca8075810ef0a9ad6c6e7791003d1ad5e82a15e89111aff7f808100ef18c00fbff1c1c2234c0e041ee3f1d035a18fdd08f6f1f9b48006cb487b4bb9ec7728bfdcb06d98f8f60a223586b907f2ed103334d26f80d12efcd08d717fe50177f001a48006c803fb8bb22fac75a2de7da443bbc00009a0000844000018ccd33300009e2225555780551110ff073fddddde107ffffff80477534aaaa6415c00000000002ce3bbc001d88887ffff8059fffffe0dd3febbbbc2488000000000590e20ee0150d97da418b98c24fc82d32d08f162a9b0774ee72c351b31dfff11f9a41c21cffeeff0d40041f641a23a1ef00893fa11425eb6037886d80bd6714701c80083ffefb8835e03c00008d0606c1a7490744700af7a09c93777bbc0e44422206a950c8419f (by decide +kernel)
theorem h12_7 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_7 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(152,0xba8976543210),(0xb7534210,0x7a98b6325401)] 1 b12_7_0)
abbrev t12_8 : Nat := 0x50408c3003f083b043c043c03c003c003c00ac007000700
abbrev c12_8 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_8 hosts13
def b12_8_0 := c12_8 34 0x263d2132111ffda50320c266ab132dc099becffeae2b0fe15856ab033c0e4018c3c80d8f2c865437f86143ce0eb078607b39b9062c22b2a2ca1e78262ad9d40c84311804500d 0x200000000000006d221c01e0000000731a10e1efff5ef3681b3bfad5225de39ffffffff088001b4000000021c01e6fbb13201de24e036954dddee21bb2239b8f505a52bf000de23a24a1dd207bae61000000000a60000000000165110e22f0002c9000003149d54ae78cb97f987f0807adee9651a096112d238423c129c6c1de010f0b40141f2e78028728ef60560dfabf0e4b23fe40047372e7a073ebbfd018239e1c220d521de14edea7de1d807e8806fb02c449645000000072950c8419f (by decide +kernel)
theorem h12_8 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_8 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(16,0xba9876543201),(118,0xba9867543210)] 2 b12_8_0)
abbrev t12_9 : Nat := 0x10500c3003f083a043c043c03c003c003c00ac007000e00
abbrev c12_9 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_9 hosts13
def b12_9_0 := c12_9 71 0x179fd84c840263d23d9139b959cc032e7cee63e7501f3c04f9b5a266f93e772826564bcf5c099aa158800ac2bcffe107cc280e52e872969031467324a40c832063acea8e2ac0cf032fe100985c019448272449005e13b4ea3547548c3a1b9a865483e861a706db289710db85952105087995b6420eb07843a5b00b890e3835873cd046921a51616194965319613130e553164a542944e49390c840ff805500d 0x125a75c008411c9be2c38e87bd9fc8daffd002ffd0f2ffe314bcf1f4b0359f5a041ffde22697000ffff78847ce24630000f71bb1a5b9cffff08e451afff800000000067a1fffe0043bdc273d8057ffef100d1bd7fa8000f78001adffa003ffb885f5ea3bbc09c25c6b58d80996f26981bd4c059a3de96067ffe0007ff8797c7741550aee68938928fdddc43cd5871bc91ef4de17e636bcdb8440046068de7ffffd9068001a6d5261e3bc2eca6f456cf13000a9b36b97af243b69ccb5de32000008e1000000000a622b3dddde14400000188a7f556ef0519959eaa66615c3b5c4400028889962233342d80000000000594000000000a200000000001675c9001eaa0cbadf6cac8b09616fd82df7707c19d24c370f6da168341055708efb44b2876146982de000eef1ff0b40141ffddc09cbe378a1cc0343b7ff8371581b7000eb011813c437f43500307f807f05a0b3c4e0e2395fd9f90f4003c08377bfbc003b600e081ae9fd5f81d80003e001e000e5f0181c6b24800000039000000072950c8419f (by decide +kernel)
theorem h12_9 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_9 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(118,0xba9867543210)] 2 b12_9_0)
abbrev t12_10 : Nat := 0x10701c3003f0c38043c043c03c003c003c00ac00e000e00
abbrev c12_10 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_10 hosts13
def b12_10_0 := c12_10 86 0x154151592bcdcace7b5473da801f2f1cf981e7cee83e75015940055f847326440bd81cc994a35ec5181d131e91b3ae4dcb047b2273674f9ed3dcdcb026ceba408349b3aa05616a8101838c621cc948e31648189a0e52e91f95cffe04818f43992520628cffea6818eb3aa372b031f50c1e062617405ab3260227244900454b54387901b87191c3008b9d74192531950dfc36d20fad0b6e0de43aa8c28b087c21d30043ce1e525c686515c55317094b658c9552544d55151d8433103fd00d13841f1 0x4fc007ec7bc03cdb05c4007827fc4d7fe3b80c01c000d6ffd7001eef9033d0028ffe110703580000000000001b634918437814da6f5fea000dd40d26b96a88333ddc7e8e2158027e6ef1981c68000018000079ac443c9bffd780ca3ffffdc000000d69fecfd121eb1d37d59e277ff22e197737dde51ccec6769d5306d54dc4d2bd380bbffda80d64e676f2b11789379521577a4b4198df793d376b90fbcd748747d042f80c7fc1fc1fffc4065e40fc0010d3ef36a5e0221ddbfa21b581ffde20c95e1ae07ff8001ffe006f0fc003ebffc4436e01ffe20090df9b4ff000effec104db5800809de5e006d3ffffec834000d2bc91ef4de176e37bb0412d77838196686d74288d111ae467f3824461786f7ffffe97700019de2003fbe5de006fdffc04001e0063753b367f75b10b6de32000008e867999e001466619988004f114aeeef00a3550ebccdd0a6a2699510cc2b94778000410ed7110000a200271dde0016442ffccd000ab00000067bc4399a19a16444000188222094fffbabbbc2885cf8715c18cbe2f2120101257b92ae4c2486af60b41e4fe8370799761b11d5ff3fb0ee001e018d2c1415a5a418318135e7160c57a084a761aa0c49a52e01c84b7d34390c8d275311ee211601cb46141907f00ffd907661e71c0e47b4402ffff85a2422b4bb829fc42200022a60e6906fa637d14e4500000003b00000003b00000003b950c8419e (by decide +kernel)
theorem h12_10 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_10 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(118,0xba9867543210),(16,0xba9876543201)] 2 b12_10_0)
abbrev t12_11 : Nat := 0x4820841003f003f083d043e03c003c003c003c00b400780
abbrev c12_11 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_11 hosts13
def b12_11_0 := c12_11 15 0x29a343c06781a2028679ce9a0c3141cc47101dc27110f423514d5005 0x22b5f81e80da9f6e6222000000144000000000016d4aeb01663c25f0f0e09c2bda559624cb3aa901d8000da0b5f0b40015a0ced8400c1c80003e39dff3f623f7860e9ac8e950c8419f (by decide +kernel)
theorem h12_11 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_11 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(152,0xba8976543210),(0xba7610,0xab9867543201)] 2 b12_11_0)
abbrev t12_12 : Nat := 0x50c08c3003f0833043c043c03c003c00ac00ac007000700
abbrev c12_12 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_12 hosts13
def b12_12_0 := c12_12 99 0x1f303c4c7d87ff6c3ff8d9f3ba04cba47cc2a3e5ed1f3c0cf9b7e517df28c179f3ac8ffe487ff513dab11ec904f64727b2893da8d146ae0dca72434183722389974c8664a519c537298899b14f9d2e51b08372c09ffda4ffe387ff4e3f2d89cc8708fc445650b38c619cc990e30f6564ba40be11bfc8d0320c7312a40c758ac320e6428818b55606ccadc204f90ed9a8f03152d41f673a40143cc4c14c044e4d0b6f1a6542c461e406d0ab87791ea8e89ceb69210704e89cea29945d98e0f0a30e8aaa38a898aaea2f08a4aaa2aa8e2e28aa5fa26a3d2ec30d62bf05c455d0c440ff80c500d 0x86c030008777dcde727f9ffef11049c44ffbfb2efe0f34d2e34e2d1235f359ff60000000f069ad79b20106d9a3682a28f87ca0934de08019fc3d9e066dffe000001e1e19e7084c8777c7d0da6c59fa74783b86db56a414baa1e46b03bf8044077808e2f0fff00fd1110378a5fb9dc87d8187164b47ab9f39026b31ec4cfaf20e26b84d1c26c7b9463e1e28d6e63f8631ef241e1e4dca4e348747bf8ff80c7fc1fc1fc0040651c22a01a821de6b1d061090de1119f7f87ff78880067ca9dbbc655fde6b76e8401de93de6b4a061080611719dffa0003bff8867d69c3bc05e45c6ba43a3e007ba263adf14e2de140f36a3ff5fc5dfc00696fd15aca45f111bc3ffbfc32cd001aec8bc16246efc46ffe001dfe002019e97ff40c0bb800db4805820025806500000000000ff36f9a94183775d79b4ebf04bfb60e0670ffeff70f80032dfffff1ffc40069c3270d611646f1be000001fff8801affffff80000006700000000780001be000001f880001affffff81e1e00670e763c5a472216b0a57777804be5dddde2013dfffde00012e5e31990004f1112aaafc02aaacce454100ae1dce200001444cb13bbbc14c400000ceecd2a111105738eef00082ff9ef000864000000001463ffffbc0014c8000018a4eb1f03b6dcbedab8e5198970df0e30e5c41e3c1c9fffc0039e001fe1a80bfe85e1badcc1be001ff0d4011f6188ab44bf308f132fa50776629dc1baf3cf0839ffe07d883f0883f9d6f9033da697f03b0c28240ddfa010a18b029aab139cc228cf013039230ef103b3962ba03b0a2cad03092f8000807635ac0c0e5c45f8037d4181e6b22800000039000000072950c8419f (by decide +kernel)
theorem h12_12 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_12 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(16,0xba9876543201),(118,0xba9867543210)] 1 b12_12_0)
abbrev t12_13 : Nat := 0x4700c1003f003f043e0c3803c003c003c00b800b800f00
abbrev c12_13 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_13 hosts13
def b12_13_0 := c12_13 52 0x38c609ffd3c554207f9572f4071fe674ff34a634f131a6fa00788c69ac7ff570664da008c0c691c7ff091c0720333b1e01dc063ea203c0c54b480d1e048041a505080980a614a1af86da411630e3138447911b40f719a6265919552991a626915a47650ce519f10f43a9643a48c8065005 0x43ffbfc32dde034fe8fc7d33488b0de01afe7d27fffd9c7f03844f8cb77cdb634446199a6686d493f2ed0ffab8d2f706f8a6688a71c4000000001e1e06f80008001c1e206bfffdfff8f80019f78013fc407400da1ffb00eef30033c00040010e00035fffefffbc83c0cfa166c4cfff5aa6d321fceddf20e6348dda25fed2326b010f3e2a07f5bb7311000000092889999e001466619988004f1116aaafbc2a87fbbb77825a8896666330af8ef00007621ae22000144222b5dddde16cc123e57cfae5f39ec31d184b9086ba03b09bff40511c5ffbfa0ec00c1fffffe0bff0804aaf385067754a690e4296558372e452168b4dae8208eb1d3e60768fc97066a0f250c7e2916f07bc5742b44452c1a01873f01f0a7d3c214a60e097e565000a47511111072950c8419f (by decide +kernel)
theorem h12_13 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_13 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(152,0xba8976543210)] 2 b12_13_0)
abbrev t12_14 : Nat := 0x10d00c3003f0832043c043c03c003c00ac00ac007000e00
abbrev c12_14 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_14 hosts13
def b12_14_0 := c12_14 83 0x1f2f64f97b47cc0d3e7591eca1cf9dcc7cc282e72a9ec904f6472601463e7801b94c4c02c27ceaf3e6139f0e74f9e027ce953e5eb1f0d3cf6a347b5602f3e02041ecbcf927ff233ff8d206268e64c46ff2379e7020546ff2238c3e206418e30f66ff2b40c5a9cc851031d67ff683aa389995b8b3352228640fa908f0307dc90328d84e4cd200a60227268303413ee843a121e9c647dec8c98b22e08ab262aaaa23a08f4ba897115c4c391e974286e41a8809c913170655192d551550cc40ff40341f1 0x80000000000001b4440ddb0f3eefe38aefc893c304408de1e02ffffffefe6de1fd0000001026b0f00f0000000f36901c25bc0042be71df1007faacd8236ca06d5142780f9b4109004363758e6f49eb5ffb4e12e6b27e1c75a1fac99bff87f440c0738cbffc0003c2d0033a02102fc0d13235ff17e80000ff1940000000000000da2622ffc86db39a731fab583b9168dbf9c23ffbfc44c708b42e6a80fcf0e7bc049ffc100a237a3fb6003efd0035a591110e081a11b51ffe000c6e8f1adb3817bba88708db35f9cd4e1ffb33977808875fa06a7143fbbf11110b32ff000effff010cf5800809dc05e26d00ffef0fcbb38d3400000b8b07c8d6877f877da1e9e6d5800809e1ffe26b03927ef90dd6e36e0e9ef6f21e131f72f7108078589b4fffffb1e1e0034d8000027079001b66a7fb74881d786f843b169f75b10b6bcb83bbc0258000001990ef6f08805100000063334ccc000278996aab77829c00011877bff384829bbbb5554100ae0000000000164e3bbc00208860599a00156668e9997785714ffaeeef0a200000000001643804380d43e5ffdffe00011c0444402024b3c30e11049193594ef11fad14bb0ec0081ff210c200fedfc2c7b08a12f5ae1bf62ea619983e6f839ff9da61ab41180004283836bec1d069c282211cb269f707b234af4c3d6968561a9699a819f536fa29c8e00000007600000003d950c8419e (by decide +kernel)
theorem h12_14 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_14 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(118,0xba9867543210),(0xb8534210,0x8a9b76325401)] 1 b12_14_0)
abbrev t12_15 : Nat := 0x14400c3003f083b043c0c3803c003c003c00a8007000700
abbrev c12_15 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_15 hosts13
def b12_15_0 := c12_15 8 0x3c0d0d311840f301dc161804500d 0x192ba9ee47f197c40000f80473eec02b1c22c2b8001b0702107d24b000000072950c8419f (by decide +kernel)
theorem h12_15 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_15 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(16,0xba9876543201),(0x9876b2,0x2a8967543b10)] 2 b12_15_0)
abbrev t12_16 : Nat := 0x14500c3003f083a043c0c3803c003c003c00a8007000e00
abbrev c12_16 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_16 hosts13
def b12_16_0 := c12_16 66 0xbcfec7ac7512f101f2f1cf981a7cbc83e772826564f9dcc7cea03fcab18d340c032e6e56704cd518d1fcdbf6a812f1399209cb260f9b5a7c94f0e255a062448fcb0fb8e04ce5031c4787b43a1ac0f03130b808fda015039b0089f6a0fb474980bc27b12197409a32897146583ac2e10e96c40f6138e0d61cf3445848694985865299563154851290d84a3950a512518e40ff40341e1 0x300000000000003780000000000000de00000000000006d000000000000036bff40187bbfe8ced002ff9e1100637bffd0001eeff735a0017fff088049b5ffa0003de00067a005fffc220006b07800000000001bea29adfc211f006ffe9f600023dc63807b94964cbdb8e24f57b0dae9ffa1c401b3d28dd8f7b1cdfd5c1e7226f1d1cc0ffec0844ef0cbfbffffffbc4433fae24537786550dfffc0000000001a72cbdf6243d2f86f5c3fe83be5a606b3ffffec834000d3d8000026f11001c5187f329103370dae780cd6efcc90d6e5ebc8feda732d6000000661de2200000a622b5dddde144ffabbbc024903ffefbb829b8896663330ae71de0001040000000208876b888000593665888ccd0b3afc04544482b8a07f75777059d7dbfd83caf2e83cd3a0588e7ef70d0760080ffeee84e5f1b650e5004c3b8068371581b7400ec03404f10dfe0d40081f100d110011c07a8058103b7fbc0b03b50eacf0dc0830e88c47a47f8003b07df01b011f4c77931c8a00000007600000003d950c8419e (by decide +kernel)
theorem h12_16 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_16 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(0xba8721,0xab9786543120)] 2 b12_16_0)
abbrev t12_17 : Nat := 0x14701c3003f0c38043c0c3803c003c003c00a800e000e00
abbrev c12_17 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_17 hosts13
def b12_17_0 := c12_17 59 0x6e5673e6079f2efcf9790810693e7741f3a80aca006e5813992e1b9608e53907325b28c0e945f34e317681342372b81cc904ac9608189123f2c206388ea8ca3c0c4c2e99809f68e851f0846501152d50a0d6870f2036011c38c8e125950dfc36f0cf483eb22c21d30043ce165a1945615486325176d125541487509840ff40341e1 0x15c0dc22c00fc387307f6f4f8bf08c2bdd241e0bff433a448779d0a221871bcc133a5bff4436fff00007bc03cced5e1de1032cc137faa88bc3778e80de0bc41dffff2065fc4003bffe000d32a7d77199a669a6e8140b334d08cb5bb1b3f21c55837ee6fbb8a399dccf5659067f440779c7817ff004387bcdad602a8ddb8221a600ff7048a8af0dafffffd1ef000338bfc0043bffc44399fffff641a000693e87f78244617873753b367f75b10b68778c800002988a577778051bbd6a2222015ca3bc0002083ff9c0001341000006b334ccc000278009c77780059fe00020011c330fccc000ab00000067bc43bc43bc164fffbabbbc28888000310be1fe1a84097dee4b39388a1abd82dfc2012834af506e1aa0022023fd407c315e82129e5e96c3906f806072191a4ea623dc422c039ef00f000ff877f78008bc78ac883d69770520000017ff2000001174e59092c8a00000007600000003d950c8419e (by decide +kernel)
theorem h12_17 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_17 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(16,0xba9876543201),(134,0xba9678543210)] 2 b12_17_0)
abbrev t12_18 : Nat := 0x14c00c3003f0833043c0c3003c003c00a800a8007000700
abbrev c12_18 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_18 hosts13
def b12_18_0 := c12_18 58 0x7cbd93e3141f3ac8ff10025e3a3e5f11fe5c8f97be7c357133629f3abcf591e09974133611b7dfd020662ab1639631204c0d5e7c0c3b0711d5f61bc26d9d01fc78182185b60113e9e02a14995020b6f1a573353289703a529863918a960aca2c22a48a882a28252aa88a32ac57f0f790fa13885a2ae610293495d0d440ff40341c1 0xc43803c0088734de3f88383ffb38cce7e1fe1fffe20006d1900f0ef7ef0036fc7fe7b94f77d1b5fcff408e0110638c06017ec3fdd6071fe1fdff8008063da1e615c822206b8ee8f016a0e699c549da9602d25c6f47a81a9a2aa0a6bcf657c389755bc736a61f8fdb9a2ed06d198848f310710d8bf2b143bb78e300000ffc40000d7ffffc00f0f0033a12c8986b22c00df451e0f201782237b42243eb121f787117bb7829d80110e3b97af23fb69ccb780000019877888000029921ce6f00051b956c6440015ca3c000020fff80000412321fade000b2000000000016440000000002c87391f5b60fcbe1ff482dfff5ea1a80103e02474c8307c479556bc60fc3c420d87b5e3174cc45de1fe207243f10612238ff76f86f7c62241bf5383df4114d97fe18b46d47c39000000073c95c4179a4d00039a2886c33e7d008620000875be8b8ac8a00000007600000003d950c8419e (by decide +kernel)
theorem h12_18 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_18 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(16,0xba9876543201),(0xba873120,0xab9786541032)] 1 b12_18_0)
abbrev t12_19 : Nat := 0x14d00c3003f0832043c0c3003c003c00a800a8007000e00
abbrev c12_19 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_19 hosts13
def b12_19_0 := c12_19 105 0xbcf807c53d3e5eb9f2f68f6a347ceb23e7581f2f88f9b907c9343e4a79f2f64b9caa7f97131a321f3ae0f591e6014628c169f2538f81886006e409862bcf701bc28d5e94047d0206680da235a8c204864dce3e55f122a7011594350036854e4879e7030ecfb0dd45d07818985c0bdc1c595de3081b08ff52501486f710e8487a71960c968a4a6a420a9210698659192960d18b0a8c8a342cd0ab322889226092e26388a8341c83f62f98b77098a86e41aa20247890f20f78bce2d7c62321ca81262ab0aa46a90ba90a84a2a22827e11880d48301528761158514a4d186603540341c1 0xf0fffffff100035802ffd0621ddaf39c3b43b4c43bfccfb6264195e04a46d20001dfffe0200737fe8000f0f0019cd002fffe2e10038a1fd61e3fffc617fe80000000019e5798a78608889aea19d63e61df8676af314e0cf055368bffe21e03df407129ffdf61777879bd5802609a221e26f0808fd00ff5a32fbe381960053196be7abbc3341c67341e543deede46bfe1febfff7fc6300600500098119d680108780f0001cc21c01c1fc43c06f21ffdfe1966969bde50f6e6cd76806fa1fe5e22000399c8458ae42455ac38fffffffff847c0de1043bbfffee065ef7de3121dda036930ceffff702dd672f38c401b8cefc40c3fc48778d609fd32dde15033faff66988f5f9972804cb3c7414cb5c40621bbc6606d80000000078001bcfffffffff88001ccb97af243b69ccb88778c800002988ad777778512dedef11092043f9ffbc144bfffefbc028bdcef232220af32dd0c44027899627777829800000000002d80000000000590e40f23f4fc97c1bdc446424bfff400397b90f02e2285d6db439e01300207c04fffefe0d473c4435047a06837bffc39fffe001af907e1107f64c83c8c45e1de206393c8e70e4018a218b616041998366f439bcb08a1aeb5f04efd000a5962105a32d7817c0002100207c000002f7e08053b965a641feb5f04efd000a7906888008a39a4138000005f10705303d9a27241aa009bf04029fe0de0bfc881f7ef77062b4d940c5004f30782770d6110dc043bc18f64d3d43114db1fe20efe2882c37161ed9873ae37cd8e4500000007200000003d950c8419e (by decide +kernel)
theorem h12_19 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_19 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310)] 1 b12_19_0)
abbrev t12_20 : Nat := 0x14f01c3003f0c30043c0c3003c003c00a800a800e000e00
abbrev c12_20 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_20 hosts13
def b12_20_0 := c12_20 18 0x6e5673e759204c31030ec3c0c8c11c3c80da15497117ac95520d41c10d042c1084405f 0xf10061dfbecff239b110e3fc5b06fe9d47ed95b42a6f111cc43487442dc5f75cf790e700000575521bdbc000b300000066948891a75912ffc231c43114ef04b003f0c42ed2011daceec837f9bc04c022daf0f706e0df1e00e7c57a418e59704e046918aca3 (by decide +kernel)
theorem h12_20 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_20 := growS level13 (certifyS [(134,0xba9678543210),(50,0xba9876542310),(16,0xba9876543201),(84,0xba9876453210),(0xb9a785643120,0x97b5a4861032)] 1 b12_20_0)
abbrev t12_21 : Nat := 0x15c00c3003f0823043c0c2003c00a800a800a8007000700
abbrev c12_21 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_21 hosts13
def b12_21_0 := c12_21 32 0xf2bea7c94e571f01b44ea3fe833c0ca1507ad5e355ad4eb43bd46f15be03122c483508c4573440487143cc481402417b10243cf844489d0a44181 0xbc33c38717800cf853038a3c2fd10e62ac80c4f444bbce601e00f0021fde37ffc3fe1ffbbc66710b98369d0369ccbac956612696d4bfd6418e8c23a75256c39f01f052007fa43097e82a002084383f7c0447b256f0bcdf3e0ac038a418fbffe0b40001080003ff3bf82d0010439fe130c6eff84a0000461db952c412780f84bc7f000350000053e2fb9c0a45950c8419e (by decide +kernel)
theorem h12_21 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_21 := growS level13 (certifyS [(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201)] 2 b12_21_0)
abbrev t12_22 : Nat := 0x59c0843003f08230823043c03c00a400a400a4007800780
abbrev c12_22 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_22 hosts13
def b12_22_0 := c12_22 19 0xf9dd07ce104093d1e034c66b1e06406830298d0c53ac66f43cc8b108341310a04a3559cc871 0x2ffd000008e969a5700b077ff70e79cd0bf73f4a8f6f16f129f0000093ff9840000278132d5deef0598800000000532ffddecef0a2d3fdda6dc5f2f8da084e1c3608a0238001005e4db8f0c4080042f2d8ee16eca1d243983a9d479492100000076a61d0c99f (by decide +kernel)
theorem h12_22 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_22 := growS level13 (certifyS [(67,0xba9876534210),(50,0xba9876542310),(135,0xba9786543210),(16,0xba9876543201),(0xb9a58170,0x95b106a43287)] 2 b12_22_0)
abbrev t12_23 : Nat := 0x10b00c7003f08340438043803c003c00ac007000e000e00
abbrev c12_23 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_23 hosts13
def b12_23_0 := c12_23 100 0xf97b27cc0f3e7591f3a80f97c47cc1028c0a9b959c4c7c8798d63738f9b9fdcdca727b83b3e6d69f3720f9dd07c3571585f1f3ae0f9d302afcb39defcb64e3cfce3564ef3cc6b9f2f7c550667326437f95a05ee4f9d5e718c437f8898053d020426ff280e537a0624503158818e23990e1cc929581b32be96dddc43a001e9ba1e062618614bcc027db816b14595f0900413ec8130842fe282602272440652409862013ee9818b22a4b8938a4b2a38b0b0a2a24e8878289287b61dd96ab002a82a46a90ea61a969a190879e1d7a29a46690da08ecc110443f407483d257453103fc1e1 0x1000000000000036b000000000000039a04d70009f9083597f948dff904e839a26959e1e243ba71f6b530f0b621136fad1e43a010c44711138571996ce69bfe8017fe69e919adc0cd0837731dc6f5fea004bed12637a5c9f58f29539bc7f87f43ffff88dbffc00000001e33a069743bbb6d035aff500000000f35c867d10f183111b438cb5e28dbaf8da7d425e1dd52bbce7ffbfffe980001a57e796b2a1a844dbb502cc004b0033ec6c04cf3388ccde927d6621ffde1a55e8221ddf8a21ac577f3bc8886f0da400003bfdc000d73cd16a92dac006d0be776986c62236b103f00b4b4f84dffc003c00003c33cc2e3d631ccd335ff414a2aef00194fa6655e140c8cb0b8f48c74738c7fc8530c9bc0065805baad2d02206ba000005c57e446bfe001e00000019ea16deae9186f1ac8047fad780378dbfffffffe3e0006d0bc043edb025036e21fde20188581b4a53b6dde14810b884ebbbc002588033340025fff01140009e000000c66699980004f114aeeef00a227ff7dde01443de21bc4014c877bff3824adccf214320af335ccc0002789c777800490ffe668004b04400000002abbbc7444000ae51de0001063ffbc00012c110feec000ab33480ccbbc2b88a80577778590e200c0150f97ff887c07a248b70c30841001009df79688888a1a6b2e2c23805338307e0380923bc30c111f870078008bfc002595a35c61e98798743983a44169f16f05ff84025800afd6d1b131140003fc3787947833fe0012e8e8985e3c7da17fe10097d86f85a79084600150022007f4740c310000f0bf4c6f9b1c8b00000003d950c8419e (by decide +kernel)
theorem h12_23 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_23 := growS level13 (certifyS [(118,0xba9867543210),(16,0xba9876543201),(84,0xba9876453210)] 1 b12_23_0)
abbrev t12_24 : Nat := 0x14200c1003f083d043e0c3c03c003c003c003c00a800700
abbrev c12_24 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_24 hosts13
def b12_24_0 := c12_24 4 0x3c0c03f04c5005 0x64b7301a9f725f8001b85fca912492950c8419f (by decide +kernel)
theorem h12_24 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_24 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(0xba8710,0xab9786543201),(0x9876b1,0x1a89675432b0)] 2 b12_24_0)
abbrev t12_25 : Nat := 0x30500c3083a083a043c043c03c103c103c108c207040c38
abbrev c12_25 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_25 hosts13
def b12_25_0 := c12_25 101 0x1193448c9a447e5738c309c62c8ffe127ff0a3ffad9ffd68550ea73519408351c6de0e6990818a140c7a9fdb41035141c1ed240a5a06f21031e481b77365e79ffd608fce445c470e53c1ffd3c383a481b71399291204c0ffe0e8189f3ffab9c409c394ba818a22325b872831031e0818f3232331b2df8fed9a731f9158801c62a4fed9e7324a15857a06290f53da818ef38c5892037d037847ff063d4ce1fd9f0fecfc7f67f3ff0b9d51c8cfef6666cd361981aeab8d6f9a5dc881531e8a7a943ea203992b0729e0389601b1d80d154207a80f074c151150c470e383ad009dc875254d8516555c55e117a45e507d417d15e476d3d943e1 0x80000000000001b41cfff4a8caaf8dbe3000b5735508d600000000000006d00000000000000e200000000000006d0000000000000369000f0eff700035dffe1e201200069f2e521bc2bef328f9e506adaf019489b19e7fd5db1afd437a9dc084bbbb2a21c7025a3380000000000001b45cdf78004124cbba32087ffbedcd6a9ffffffff543395600000000a0358000000000018696fe44d9ff0bd06b19ff711f607c3291bd31574004335bd310599f68c64dfa8f3f2b1ee5806d2061c3fffde832f6d3cb4000470691380e3e1800d68e328c3c8dddfdad1c7334ce9f9754d9afc821b524b9b734df792caf9904be433304d83cc89a410eef0c78bff8da6c477c92f0b31a423c010f8fac666f8b2e203ffbf0a6b735e0769903b19e22d063c593f146f44581a25e40046b3ffedda31200632c0010dff2e006b475cfe5eaa0891bcf7093100eede138ea0be64520b861b6742f837c8c9ccafffffd20d00033a513c47ff2a24cf8b3c1fffe54e6514c25c1bcc9a06b7ffffe8f780019c000000000000038ee300166fbd4f4df7fff4fffc8398436d3bbf4108b34b258b335ace6614000001c1ffecd28bed4fecf811537c9cc2434888398deed07a90f10ee91c64be15bc3bc45c6f00000000000000e3e8eaf741df0c86d3c73ca41db43a5bde5bbdde012e00000ac3ff7777a12cc40cc480d8867803177e44664013c400001887fbbc00013665e9100004f8444001ab3bbbbe0f4ffef00008a20000a43eefbbbbb0abffffc444582b80000019a00191100006399a199a1ba16511204a200000c4c0e1d793fbe5ffdec03e022c0215c79c25980a215ef7e71039586dde1a935940310a0009f79d842f588cce0721dd3c01b8e93989288ffd3cfb83d76ccf487c92dd950c59f (by decide +kernel)
theorem h12_25 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_25 := growS level13 (certifyS [(152,0xba8976543210),(118,0xba9867543210),(84,0xba9876453210),(67,0xba9876534210),(0xba978621,0xab7698543120)] 2 b12_25_0)
abbrev t12_26 : Nat := 0x70c08c308330833043c043c03c003c008c308c3070c070c
abbrev c12_26 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_26 hosts13
def b12_26_0 := c12_26 34 0x7ff1b3ff929ffc8503142818f240841206578fedc28195b4083fa062890317a7ff6c3ff921ffda4ffe9c8190a40c86a062f1031de818b9332c91771d81c7f044c4331833c341070630f157417d1c7503d 0x113068e299d5669bee2559d7b21e19aff6a0bff5845c0db000000000000037c3fc00000023be716b10eed00015cf9537fef0e839ad5416f221c3b98dac43bb40005725ea621e9f9381bd817ffabc06001ad23b76935968ccda87f80780177781c5c4041f9fa65dc6f8bcacf8f77ffbce3bdc545e43bc666d360001dffee086b0c2219c3131c236ccc8ef08896b7b1d7ffffffff4c000daef277666fbeba1751006668004bccb4444100a288cb5557bc1644400018bbddcd22220ae7e0000c440001487ffd5bc00155290f519183a5f90fab768893a4dece0e7706fa29c8a950c8419f (by decide +kernel)
theorem h12_26 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_26 := growS level13 (certifyS [(163,0xb3987654a210),(50,0xba9876542310),(152,0xba8976543210),(84,0xba9876453210),(118,0xba9867543210),(177,0x1a98765432b0),(16,0xba9876543201),(0xba97863120,0xab7698541032)] 2 b12_26_0)
abbrev t12_27 : Nat := 0x34500c3083a083a043c0c3803c103c103c1088207040c38
abbrev c12_27 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_27 hosts13
def b12_27_0 := c12_27 138 0x801df1c04b2008a1004623810240d451ffd5ca9c704f8cb2f3f69516acabe908106a2b27d2062608f1803341f2091ea063a4a8b5a7f9a840110917c7c8358e81a7e2a2ae919ea88be404814b40c5220089d003ae81bce19a021b18748be0a545ae3fcaba00740e25fe712af40dbba06df4ffe907f9a9280aa9c4c009026081b713fcac119e3c901be72ca040de4200781004607acc540de10e039cffe0c800dd3da9f1cd320acfa67f95538dbc1538d5026867f6cf409791fe694a9bca735192b3c11fe698a9c6c6347f31a68205e95031de478a53d663152d7d031ea8189e3ff7b9ed3b4e364e7547235be6974ff453d4a4f3122531912820091ece1f5100e5ec8394f071f7e3882706e5b832e408b99007dc0018e81031e07839a2e8828422604a1e7008e1c7075a012170871ef3e21f094e61d89466d0d96d259196165499666913b45e511f4d653385c6553941fd 0x1408cdfca7bc1b8e3f73400c1a14065408b3ffff7ec06b5d604eb00768236fee722000105318b1aac74e3be0cfaea9f342c79fb37aada1f35175301b603a709ffdfc6038ab597c36458a613561e9d5939c32ba78ac078ccf9977a97dbe1a24a67ceeed2b73b9999c553fff3fffeb46fd7c86cc000838d21dbc03ffffe465ed0017ffee9406b5d42abb26eac66b5dae0243ee0a19be012c01ff9ffe67f48cb978f7dcf36ee797ffff4c8bfd800400027f9863c10418eecf3091f4d5e715103183817e7ffffc0cffc442bfffc2a33a850426c845350df598509e7ddd286d96ae875987617d6a11978a2f2e1adaf93bb4bc705838a17d42a4400ba3598dd71dda6a23199ff75ff6180035b8e565c5882bc691c29fabfe258c3ee3be05401dc0d71c6e3bc4d385d84e6af008812eaf7d10782ff48ce29a5b3451fad33a001dffff600069be27903c8325f36ae6d048440f0d35cf871e5de31c195cd782ba640de67b4b35c66f1fb4d2a43b5a890d7a137a22c0d22f200135bd77882ab36461050eaef0bd34c39e5360f2bfbb33c5973e1a6008615ee18dffe73a328000003ff7ffc69f2668a1e46217e84a51a4f3989538fbc433e0cd88335ec2eceda205261b5bfffdb7c93f4cb00000020cffd339f18a495a97a8cefd8ed5249505dd40bffff6a05b7688537fd28e99e20e42adebcf334963823bdccb06159152aec66b8c2f89516a6ffd184ea7c5911a1130c0000007bbff4ce0a47f5c19f64654bdeb34200c5bfffe009d8000636872d285ad8e8d334c487a88e2829c6d91106e669a99ae4222cdde3ce98fde74688af765fc552d9f9f4d219d755a4c0b865c3484aa5b3f39f9435fe0ac80ede1411b4820977c821df69ccff9c6871000a09ce53ef1a920ecc2da896e577804d12000062efccc80402787f5777c013450801480002100000530000006732f887fc027a222200d4e73bc002080000158000000d40733bb78249ff6e67784900808818885330000521deedbbc20a7ffffc444402ba00190000003311000063fffc0000402bccd1ce21de0ae000000c4ffbabbbc24a2240944000018c000015885fddb99a21753e04355b96cba1dff8403d6079de8822bda7e74d08e9801dfffffffe11f55bd6e1ce42c088608e00443fbbc037bf0ac30dd9ff9601cc2133419df7c38c390d084b0511e1ed37a37248890213000006218888803d950c8419e (by decide +kernel)
theorem h12_27 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_27 := growS level13 (certifyS [(152,0xba8976543210),(96,0xba9870543216),(84,0xba9876453210),(67,0xba9876534210)] 2 b12_27_0)
abbrev t12_28 : Nat := 0x3850043083a083a083a043c03c103c103c1084207840c38
abbrev c12_28 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_28 hosts13
def b12_28_0 := c12_28 47 0x2069f9037847f9a540de4206ddd020da55f4b2afa7206dc5025ea7f99d3fccb204d1d025da812f64099ba04b990267c810204083820407cc8b2a8106e4080e991798fed9e8133d409a318afd091ed40e53c06e531e133c1ce174014111078472d19942e509f436d899466918f46e1 0x22a08889a73f286dea1f727ff3ac99cfbc110003fb2348f80000c306f9952bc7fc567c8179cd1b6f10a1eb9d9ac665d366939eb038a807dde169bddc717ed816e3c82731beb6ce150fbbdf8da2469dde20ed59a6af14c53b70b53485423c4bcea02c39af7d08f82ff48ce0c42dad12bd34d6b6f786c1aded66d41a510e6ec8658e3bebc2162c1b433a16fffd124e8fb39ed0fc4cda912613ffed80027cb38077b238bb4f33cd801677b467a6903ff8b2113c3329001eefff700035ebf7c247bcdc887140e6f9fff1eb06b5840bb4bf39f3c3aca8082041bb9c5b66631988004f5acddde082885db9778016444481480054000000cc4440018e6887110f7859305cddc070197dceb67e1ca802d86d88e0003750000001fb2c0bbf4c490b1ebe0dc61b8c8cc47864c540fc92a1d50c99f (by decide +kernel)
theorem h12_28 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_28 := growS level13 (certifyS [(152,0xba8976543210),(135,0xba9786543210),(84,0xba9876453210),(67,0xba9876534210),(0x958473a261b0,0x25431987a6b)] 2 b12_28_0)
abbrev t12_29 : Nat := 0x34c00c308330833043c0c3003c003c008830883070c070c
abbrev c12_29 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_29 hosts13
def b12_29_0 := c12_29 208 0xa9bf254e4a3ff8da007c5003e871b4b400fe953808ff8f071ba53898d206284a9642818b92a594a058c4ffe484123d19a0f9572207302480da65e1e9fd1e55c872a1739515bd02c3241ac722f90119ea9032bc380a827c6e91e2e0a8af045f172a5b920650c701f26cec23fcb9204c28a965454b712a5ab917c7cff9207ff211c0811cb184ffe006c63719a0b15944902f165651322f67a061f8abe20545c02b2611fe5a4ff92671b9c38daa1c4b04e2622712c93ff6e957c3cff2e6801d940b1a14059d02f92467593675c957d80e25947f96a40c5e1cb188e59645457740985a003989f12a813073995aa040c4fed2280da93d7d815958cff2de54dff408191fda68fed32634643fa042007e8a8b7e380b140c4f205858ac9ee8195b23c33959304abec28010729e9f1593e09e0b65011f4007f1047b0f648271a5838d98153418f64708010a29e9e9ed469002026ce71233d09c6e04a9c8e54d0f38d309fae18f6a22751992cb69176674ba17254e98153290a7ae846d421f249252fe1281283e9b4397f00e54f038fe08db3c386f80dcd31155286dd482caef03ed280c6d4650f8486f63866699a202118c6830e0981a46d4e833d00d0b047a71d70ada2b38af88bb22b8abf08e8abe0afc0b6a09c8bb0aeca22ea8eab728d8ab32a8cbb2aa8abb22eacab698935bea17111f41f590d4c35947603d33054f5 0x100000000000003680000000000000de00000000000006d00000000000003683d3b8d5dddb69b7c2c472a222499affff8001e001e6705639aaf13b9bce2802cfffffffd9a43bc80cf30b74ca4be8a877a7551a611e43bc0042da6f253134b483000d2b11964f57c113379b81a6bbe0f3e0de614ac0b5787226d839aa4553ee6f369961905de21e735ad5c001e0023fc7106d65ea07c3d32801fffffff60069ffdf1e886195ef60083869c7a67b7ff867980c6632aeffde1e512e94b7e3643705469aebb633352e732ac15456abffb0ce9873f39c0e969a6f807f80001018e1606b7c7a118348ae82199bdb90696457dd66422446b000000000000036d04433a09e006159dfabea47dbc6b70270b0878b5cd31de9e725bcc2651823418da613e6bf72f9c967ac17c9621636de22b26fe1aa867853f219f7eeaf50415da8dadd020fcfd332037c3b44bff77c4beb3e5fbffffe065038d5b90e93699dfabf9a45b465febc3538300000d28d088b5951e826d4b96c263613c40e3467ffde83ff9cd780b23bba1692f87fff88040281969e0027ff1f6067403ffec01a000d363fa661df34d1a592cd9e5d42230988a92877778be70af51106d0033ed45c00ba58446949748c04ad778d364af6733cc90c63ffc4000167dcd7fb7f87986885d780968d4b4b0cd382c52facd0967f73f0f7090cbb64ab678fd070c69892926ef770c6167316d6d0890d677bb12c58754cd79d80affcb4900d7ad65f49a6c0c33969a07658ff0318f87bfc5684ba69fe102ea954f17ffffffffc6d718c8d36b48ee1c834afff8506970003596cb45279a1650dfdb401164109b0d67fd5b7a7c896561963e9e77f934e65a619e649d8cfc9571938d617a1c70cca06c077641afcc448aa689441afff86859f7a57f600837e5646630cd077330b3063818fe50faeef19ef6ef711078be6709108eef7f6063a33ff97d0d44cd21ddde22000018696f1683bad98ca2ce953268a4d1a5ad7a4ad802818d2ae6da8bfec0caaae405d4293e33d445a0f6375b08df617cb4171e446549e6b4c9ce1bc6bcf186c3a7bddcd36b8893c304444d639ffde21ffa61a6b950ffec000b0da20011fdede006502aedc1770350d272a1ffd963161a55778910615ef1affff8000000006773d59f88778886b6800000000000d30932f0d810ef1a695fe244185fbc6f3af83def452110e31390e977a1f78d7108ebf71d1d333fedfd68972a9760cfe0885d1c206f9c60bbcf91c632b1db12152be22358fff6fffffff135abc95f82bc87acdebbc48834bf88c7c314c86bf4078d6814ff5c634f0c78e46bc3bd293a6ddfc03ffd36ccc28832f000b25433df00ff00000231841f401ffffde6966427b9e5da5e6b07ad6d090b6b16ba1ffeeef04bceedde120930eef1ee086e33d1088827fc000019880000310ff33800026880000310ceee00082000086200000ce5de9107804f0000006288888035299ddf0082890802d0000006230eabcd00963130056021fdffde0a61a0000c4c0001487ffbb334029ddffef33300ae1ffffbc000a624000a4000000cc4400018bbdde112220ae20000a44001dde000ab33473887782b96ff80110491000006300000562043d9ffbc16438403b143465f0005fa47f8803f738c3d84228001903539141ea7ea1ca07ee49e540e40f8ef407a57517f9845da821807248bd120e568077af44795ffe6872402d4c3506f7f0073f95df8de125cffbc41c80019400ac009a00559ff6001cf16f93907f6ea98834453efa100dcc6cc0ac27df481cd60ade06efe1cd207600442b03fe2024f47df363915deeef03731112062a150c819f (by decide +kernel)
theorem h12_29 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_29 := growS level13 (certifyS [(84,0xba9876453210),(50,0xba9876542310),(16,0xba9876543201),(152,0xba8976543210)] 1 b12_29_0)
abbrev t12_30 : Nat := 0x14e00c1003f0831043e0c3003c003c00a800a800a800700
abbrev c12_30 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_30 hosts13
def b12_30_0 := c12_30 19 0xfb0e03695024383c0f0c7231624956cd4f354dd43b20742590504239427e0191015005 0xbba4f224cd233a39f80800790ee809b52e60da37862ef6eb257580d41ed2f80103e5fecf7ae23eee5b6ac11702704bfbf00a4386f90404741bf00bc03e4418a775043108b6bc33305a088720000fbf8211fdfd7931c8e950c8419f (by decide +kernel)
theorem h12_30 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_30 := growS level13 (certifyS [(50,0xba9876542310),(33,0xba9876543120),(84,0xba9876453210),(0x9786a0,0xb0769854321a)] 2 b12_30_0)
abbrev t12_31 : Nat := 0x14b00c7003f083404380c3003c003c00a8007000e000e00
abbrev c12_31 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_31 hosts13
def b12_31_0 := c12_31 50 0x3e7591f24d8f9b907c9373e5df9f2f88dcace6e7f73dc1d9b9c7dc79b80e59bfbd9e71b99179ee0f0f9d707ce983e5efa061d9f619e06261863eecc027db93011392209862013ee8130bac0c495545445eb44141fb0eec8d521d584d18bd20d09042210f3c8cd207443f03fc1c1 0x9314f6cecb2c6693bbbbc00042ccd33c87bbb5e81e4075a006004b3ffde6b7fe7ff53000f99f63290f0603819ad0fb60081765179ceff9ffae887ee9ac018020001f86675800bfe7ffbecce27137b7b0cb85b4e600000000000000e7ab20313cd1e3337840ffefc88c2f0de40003fbffdc00d72a12d292aa0006dffdffff4c0000d280080002d0000379ddc88fc794c44719008ff5a7f86f1bf7543ae0bf5b10b888a57777805121ff556f0053dde443e6013eeef11110002c947780004110c3f330002accd20332ef0af32dfccd110a778883887782b8730ff1128f4bfb850d02e238a52cc6d08fc8000003de1bc564422b8b7829e5e02001efe10097eff795008a1be3e0c400010f9103e616690670f28f067000000c437bbc2ffa107f4ed8852c8b00000003d950c8419e (by decide +kernel)
theorem h12_31 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_31 := growS level13 (certifyS [(84,0xba9876453210),(16,0xba9876543201),(0xba8732,0xab9786542310)] 1 b12_31_0)
abbrev t12_32 : Nat := 0x15900c7003f082604380c2003c00a800a80070007000e00
abbrev c12_32 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_32 hosts13
def b12_32_0 := c12_32 24 0xf927a7c9343dc1cb8fb7012c79c6dfca8fa0cf03138d1027dd0717203510908845674415015076c2810dec879037c181 0x890060069627e91d5ffffffff808001cc2302d0065010d38a01af1188bc332398ab20313d10ef3398a9bfbd65de21a7119e9bbcb8879c073b2aab5982077bf731996aaaf342ab2abf910c882d9845f83627e4be005e001be87107f888e585ffa6023fbffe0b400010ebf44c31dbabc1c222e97c310d4a3d5bd0ee00000188726570888fd6798c5245950c8419e (by decide +kernel)
theorem h12_32 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_32 := growS level13 (certifyS [(67,0xba9876534210),(33,0xba9876543120),(0xba874231,0xab9786521430)] 1 b12_32_0)
abbrev t12_33 : Nat := 0x11300cf003f082c0430043003c00ac0070007000e000e00
abbrev c12_33 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_33 hosts13
def b12_33_0 := c12_33 23 0x3e74c1f3ac8dd0127b83b71e7e61b99320f0304fb72602261be64562b30fac8d5050510d213412f120481d017c411 0x240000043ff8000e63e8dafbd387d9ce79ae2a90e076d41c58888a5e2d84ab4ea76081fff86f111c5d000002de02f238d5286dbbc311f971110eeef0002addde222200059110e2ef0002aa513187a4544bedd10df5e1252b147143f0f2fff0011fe90f71008bf7ff82d00007cf0e3103743d23c1a9c33c419ee8f04e000360468f0aca3 (by decide +kernel)
theorem h12_33 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_33 := growS level13 (certifyS [(118,0xba9867543210),(50,0xba9876542310),(16,0xba9876543201),(0xb8543120,0x8a9b76451032)] 1 b12_33_0)
abbrev t12_34 : Nat := 0x31900c7082608260438043803c108c608c6071807180c20
abbrev c12_34 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_34 hosts13
def b12_34_0 := c12_34 93 0x1c62bcffeac81b763ff32a06f41035bc464cf232691ffa08ffd067324740bfe91711c8fcb07325061f68c7be47d6540de39c6dfd035aa47e553ff3f99952d0301271b9a32e6d9c6e21031ee8180540c031c6e8ce207e818ee36752a067b0e3194818083ff40205ed4e97e471ab038beb9c6cdce62c07315d38bdf9c5f68e352a6656638c609b3b01033c6817b43fb65a06299020d8733432be3495d5ccada722a6870729e11b0e88d0ee45a4c08c4403ec788fd28401431f1caea0e551231b0e043912837f7274255a914e7f014c6532946e7529d6245ad06f417945a54990d84f29 0x157ff4c73a7fa31bc0000000000000388017fe91f166f1b5070c3027c7c09af8fffffff00798f144b7c5f8bbd46fcdfe2cfffe5219d77b820627bf99ad001e2cb000001acfcc9d08ce2c78daced4055b03c9338889efc92e6ad0de2cd22c007e72339bb77400270cd1b7af081325c2e4038b4c03fc0000331ea2735d40f89194c31c120ef0a8cdad348cc30f9195ce7c1bc001bf03665597ff9d791ab99ee29fb9e9406e0db888d19778300c63ffffdc03c000d6b712ef3a67a1b9c4fa8f0000000834dbd218858fb6c9b49e0e9e7e68d81ad99eef030807734b0fcf83487700cfde1e0061d2a5c6dfdfe000001e219d5e422b03d7cc34930a06ccb91d4cdeb880000033e38d67f0307c744a44d717d4093bd1a40d7a652dac0af4033b853592a8ee3be71fb0de1f0b6bae1bd6f2451b1bdb534c49eb39c3be3194f88088fffe298cd11c57f8b580679cfff24f6af8cd2aa2b1556dcd184a5df2ac2a66a34aeed5c5e3ecf469da32a403f81d90e2fd5e1dfffffc33f4dae031ddf2335b6a87780a35006925295746051684e2f0033b93d8ecf1c41731035948e501cc1bc44a1b5be426f4b2f10fed98c0d24b0ef14726b5f6dffffee00092400085ce91191004f10e2200000a3599ccdf0864200840fffcbc009bc202466601440ffecdee09b337b7ffb8c2bbc40800cc029dddde222200ae208feed58055100000000933bc3f844fc2ba08800311043bb777042ea7cc2ee928b97669a614a53052e708f2c77d34104c387ce808a0d1ed21b96008f00f49a7ff44047efe1aa60fdbbffa41cad31cb8391ff1e5a0fc0017c96ffec011c4295e9e6248169f6052492003261d8c419f (by decide +kernel)
theorem h12_34 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_34 := growS level13 (certifyS [(152,0xba8976543210),(118,0xba9867543210),(67,0xba9876534210),(33,0xba9876543120),(0xba97864231,0xab7698521430)] 1 b12_34_0)
abbrev t12_35 : Nat := 0x8b0047003f003f0834043803c003c00b4007800f000f00
abbrev c12_35 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_35 hosts13
def b12_35_0 := c12_35 85 0x1003e88022a400fd1ed444f68487b51a3daa41ed3d8f64de7afb03d9209ed51d003fa801d940115a0041cf6a2e7fc903ff850a5cbcf647c800fe3d91c1ffc04e26242949e3ff8c0a58f0fdc8a801d63ff189ffc24fed347eb863fe49a007c4ffe367ff213fb489fae0d0044e7ff513ff921ffd4852e4c712f73fb4b1c4ab8fdc88712c93fb4c9d0d61681ac39488da84781834ac01b0642b07c0746e035ed81a54c880834ad9e3135845cd0f045d13714d3515d4755485564d15b453d30f4c5d03fde653d344fd0dc41e1 0x1000000000000036887f778a61d7869034b25f8b7831c3acbb0221938da0639aabfbc2f6846147194ffff80892f6368444cc423bbb48ded52aad4b47f0c37cb6c894cf0efc2714fd5dc94212a09bcd368772f6c57e6f769f7c728ebea673fffe001e000f19e0001ffe099681affff8000000006711a216e51378c355e4d3da34ca21c70ff0000032ece38a9dbbbc75a6006976b5288c14c006be5ae77327322e8349717b60d661dd55fe20809532ff1efe21fd0031ffe1ffffff0031ec31e3d2d31de35c3c03c404b000359bdbc9bbbe0446984a075ba49fbc6bbdfb452db32e32fffeff38c3c8be043df6be37c06579c485a5a658635fe4401bc1fcc6ba27e5da90ee619df7fa076879898ffff8023e39e5f5fc4b72bea0006b0bdde8a4f904436d13f2ed103af0cffbfc03ff40c0c6ef0110efc4010d7ffffffffa83dc6d00feff0fbf400d2079ff85c560446da067768f9139a6b3ffec41fa00b3adb224544e28cd6881f77e5dc6186d7ffe900ef015e54b2782c49f0b4ce22000008e21e6678004dffdde020013e66a2180004f110eeef0002a87ffff0041ffdddde011c444001886f77ff041755be8866415fff638888005711158eeeef0b260f3c44d7672feef788781178f7ef8108a9e0542d1d1587e911fffc7fc03f02effec011f78f9106bf443c04045651781073f40f4f744540fd100df85b8618b2c2fe0d567be618e99ff272916eef7801c888810039333200073c000001b880000039950c8419e (by decide +kernel)
theorem h12_35 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_35 := growS level13 (certifyS [(84,0xba9876453210),(16,0xba9876543201),(152,0xba8976543210),(0xba7632,0xab9867542310),(0xa7b65140,0x6798ab103254)] 1 b12_35_0)
abbrev t12_36 : Nat := 0x2c501c3083a043c0c380c3803c103c103c1090206040c38
abbrev c12_36 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_36 hosts13
def b12_36_0 := c12_36 37 0x10314881bc83d93ba06f08835907b55140d3f1ba0d88358e6ce573da801b3aa1036ee6cea738dc5206278f69fe81b713daa8205ec5003b88022d3ffaa07d4341ca780cba10bf049061902088e1e270871ef3c2515943e551941fd 0x28f8fe0a10e8fc9c5335343791854ca03c3cbc863fe4d7c0017fe684018d7eb4a800bff701a6f30ba85890d2676010ebcf41b09c73ab8c2112f94da1be8404ac1c8264538966b0007f8580ce000dffa9bf00339101bac0b2d1e071bf96c378533dace2870d0ef00000b1c45eba05a5ddd246f2c954d260079636ec4e2001ff05935bb8488819b0ce699e52d3cd10e268e348155509aadaa37e88b678873bd235d262277ff34e197d3a888fc537712eb330ccc4002789e77780049000dbfff00a22a1dd55ba144877c88888c2cfffed000100af784840877c2b865fddd99a21753f1d3fca05cba00efe96f126fc39130ef1c5a96bc470b5a139924b950c8419e (by decide +kernel)
theorem h12_36 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_36 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(118,0xba9867543210),(96,0xba9870543216),(0xba9821,0xab8976543120),(0xa9b8756430,0x89ab54760213)] 2 b12_36_0)
abbrev t12_37 : Nat := 0x2cc01c30833043c0c300c3003c003c009030903060c060c
abbrev c12_37 := certify 9 P 0xf81f03e07c0f81f0167 12 t12_37 hosts13
def b12_37_0 := c12_37 38 0x2062f1031727ff1b20d642007d4e369841ac7367389b3b08f6a348051b3da8d9b39a5003e871b4b3d9209c6e710313c817c63f5bea06578f648441abe3ff8c1ed445003e25d1122c22507a6f81c7f010c60cff114d55715555507f475d 0x2000010e0000003781d5dbc6c201e0de5c43d99968cbb9c72829ffef76509affff800ef88018db7b287770c3da9cf2bbdcf3d29ab838ad14f91046ed069ff3e5a1dddecf9bf9c034a35542b838811b25cc9af2235e85f2fffddee44714edc488b12f851be0306eea6a7f034ab5169329a02b4defa7037bb0fe31a4bd740b4bb3e4cda3bfc402b427fbce6aa81b16ddfb8d9c70000000000f4c6f03fc057d8185c6bd64cc11fe3a76073f131829eaa8a06b01e8fe5e521d1c73076d110f0efa81bde5a382962a742da226000c7ff00008804f99a66600013d1196eeef782ceeeee691110592e45c822d6b97ca2df540eff83dc38224897784f021a4e8e127aa56a01c8a1d908419f (by decide +kernel)
theorem h12_37 : Good 17 9 P 0xf81f03e07c0f81f0167 12 t12_37 := growS level13 (certifyS [(118,0xba9867543210),(50,0xba9876542310),(84,0xba9876453210),(16,0xba9876543201),(0xba983120,0xab8976541032),(0xa9b87564,0x89ab54763210),(0xb953427160,0x9ab810325476)] 1 b12_37_0)
def hosts12 : List Nat := [t12_0,t12_1,t12_2,t12_3,t12_4,t12_5,t12_6,t12_7,t12_8,t12_9,t12_10,t12_11,t12_12,t12_13,t12_14,t12_15,t12_16,t12_17,t12_18,t12_19,t12_20,t12_21,t12_22,t12_23,t12_24,t12_25,t12_26,t12_27,t12_28,t12_29,t12_30,t12_31,t12_32,t12_33,t12_34,t12_35,t12_36,t12_37]
theorem level12 : ∀ h∈hosts12, Good 17 9 P 0xf81f03e07c0f81f0167 12 h := by
  intro h hh
  simp only [hosts12,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h12_11
  · exact h12_12
  · exact h12_13
  · exact h12_14
  · exact h12_15
  · exact h12_16
  · exact h12_17
  · exact h12_18
  · exact h12_19
  · exact h12_20
  · exact h12_21
  · exact h12_22
  · exact h12_23
  · exact h12_24
  · exact h12_25
  · exact h12_26
  · exact h12_27
  · exact h12_28
  · exact h12_29
  · exact h12_30
  · exact h12_31
  · exact h12_32
  · exact h12_33
  · exact h12_34
  · exact h12_35
  · exact h12_36
  · exact h12_37

abbrev t11_0 : Nat := 0x41003f003f003f043e03c003c003c003c003c00780
abbrev c11_0 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_0 hosts12
def b11_0_0 := c11_0 33 0x556c4377d86f0d2aaf651de4a3ba462382a8891bc22aad1d5449aab6b1bb4a311e548e52a88a550deaa249e037818e3b68808e3c8702bea5631c8de4c3a33d87d83fc5f3005 0x9fff6065bbc061b00040cd222032ffff00fbbbc0bf00f97e08838186ee21e0001ae308000000000000cffffde3fffde465027ffd88888599dfffa065bbc05f78006978224863e001dffffe25bfffe01f777817e11f20c1106f3090ffefffff72daae8888000dc1943ffbc43dcd030ad0043bc2222318bf2590369ccb18888000000511116aaabbc2abbba5555110ae4f777803d11110fffff0b2229fd5ddde1643a83740a03a5f8f6800334e9088072ed3087e56340c6474444441adeeeef06e11111066950c8419f (by decide +kernel)
theorem h11_0 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_0 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(33,0xa9876543120),(152,0xa8976543210),(135,0xa9786543210)] 4 b11_0_0)
abbrev t11_1 : Nat := 0x43003f003f003f043c03c003c003c003c007800780
abbrev c11_1 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_1 hosts12
def b11_1_0 := c11_1 57 0x122708c40752382aa234e250aa821188e63116147689c4c551836a3bad48e21ab1b55694aa22555b2aaaf9555ec712f06f0a28eec54b78aa818e2281ab245568eaa1c86efcaab6255118376a154388dcb5550dcf01c7e587d488f03562183a5b071c3440471de0e3cc7c94952dc8ee26f11ba98d41fee7197ac0345fa1f1 0xc00000000000069400003c000000d2077ff88000f79a40ffbf32dc1e30bfff4704388aee0f99d88480185fe21e0029ef30bfff487ff78aff3fc0f777910c680bb7fffffd8c6fe90f80007d184000000000000ca00000000000065e1fde3fffe20630f000000000032f1000000000031ffff00bbbc3cbf00013b4443c4c67ffd82221805ddffe1fffe2017fef97ffff8016d01088777a0018ffff8000001e5fe001e7dddfe5b847c8304439cc27f08f8000059877ff88010ef16c0ffbf21bc2230b0004fde220031efff10000f02d81ff7e5ddc20617ffe8a777695eb1158de10b498ffff799de882cb59fe6d317dd6110eef0000268880003199a66600013c444aaaaf00aa222000c41dddddc10ddcd2aaa91057cf778003b1111ffffef0b2229ff5ddde164586aa547846ba0e09f2651175d2d52e16a340d419d83e2fc3984fe0e9b492eef7781b8cc4481984444019c0000001d800000039950c8419e (by decide +kernel)
theorem h11_1 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_1 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(16,0xa9876543201),(152,0xa8976543210),(135,0xa9786543210)] 3 b11_1_0)
abbrev t11_2 : Nat := 0x47003f003f003f043803c003c003c0078007800780
abbrev c11_2 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_2 hosts12
def b11_2_0 := c11_2 40 0xaad4148af244cf5235ea3b5948d92a5bc48998aabd95414a8eda51db2a30614744aab53555fea96c154152a87b51836aa099543d2a5b95568eaa1dd54371f2493c0c71e30e9488808e3cc3b2b9b4c7a0ff7968df45fa1e1 0x20f010e010e00338a94336ba7ca535ab5e64a2422d997a7f7721eeef18c058088de19091affff78fff08818e0888b7717de5f2ee165a4378b3bffc3f34cc0b708f9771ce68185de21fef900330fe80016ef19819405fffa66599a67f9fe0799e44663fffe01f697717d8801860871118c1e0000065bbc670ffef102c000c337ccb34ccb0b7cc8370f77f50c6f000d2c4b848c7ffffffff8440c74ffcb440ccd2fefff0ffd3002dde22a955fe1131b5c2053997dd6199a66600013c443bbbc000aa1ffffc0105dd5a2221005711159eeeef0b26177a1202392f80468ae94491002fe0df5c77931c8b999e000e44662000ec0000018800000039950c8419e (by decide +kernel)
theorem h11_2 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_2 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(33,0xa9876543120),(16,0xa9876543201),(152,0xa8976543210),(135,0xa9786543210),(0xa6524130,0x6987a210543)] 2 b11_2_0)
abbrev t11_3 : Nat := 0xc1003f003f043e043e03c003c003c003c003c00700
abbrev c11_3 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_3 hosts12
def b11_3_0 := c11_3 29 0x52eb2a5df54774a977456226a68c54d2aab0a752ee6aa2214d262b0f856238a678147792977c551227d488f031d2d03a5e980afa958af233929e83fe00a1f9 0x18000000000000d38780780000871a400000000000067f0ff0ffffef232b439bc65bbac61b013ffcd222032d73cb4fbbbe8bed810d4c1121533fb778fffff7d9940bc1bc2222146778f6f196ef097e58021de088a98cb1dde3eeee530a025ff82210061dfc3fffffe25b23688100005519c601b41b54e658e6699980004f1116eeefbc2ae6677199808590fffff072229fd5ddde1643a838d008365fe16010626123d20e7e7ebc98e4700000007200000003d950c8419e (by decide +kernel)
theorem h11_3 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_3 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(33,0xa9876543120),(152,0xa8976543210),(118,0xa9867543210),(0x9786a0,0x769854321a)] 4 b11_3_0)
abbrev t11_4 : Nat := 0xc3003f003f043c043c03c003c003c003c007000700
abbrev c11_4 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_4 hosts12
def b11_4_0 := c11_4 75 0x1253ca4a9310000935b14b85a975851da2a5d6d4bae2977351dd6a5dd94bbba9a343674c7294cd8670cce336166a68c4e53b9b33a53498332494d27a99e3199fc6c3354cf028eec5510a59b0c400dab0a4394dc6ce2ce5379b3af531e07280941c81b0d6561ea7295158881ca0349528e79d50d47d488f031f72418ec952d40e96c54ae83a4e2602a96a981a3a5b8695b3d38eab8b5c46e257561ad4d4e6a0ffa7ac0349fa1f1 0x8000000000000ce000000000000650000000000003280000000000006900000000000032f00f00021de2df0ff0fffde2231800000000000194000000000000cbc03c00003c0b7c3fc3ffffc40c600000000000065000000000000328510eeffffb79945de1d32de9e30be40239a33c461437fcc002044c3c07bc008778b60fb1121bc222fdf02ffde220031ecb378fbb9b8bed74c87044648c6ffd002eef002fd002ffd1110031bff400bbbc3cbf400bff4443c4c7c07bc0003c0b60fb112eee102fc023ffa21000616ff10000090032c10ef0000301777de21fff6a030b80000000480194ffefc444300bb0de1f32ddee2fb221ccd1e522dca21e2eef25f31c05400000018be648f1f77d4965b30e1c1104830bde5e00013e593f7fcc00002cc27fffd90ef00185800026f110018cffffb2eef0030800027a2100061bfffc4002400c22226599ddde2fd3c2053997dd6199a66600013c4cb555bbc14cc00014877bfb3848298880003107777f704311000062ee691110882b9cf778004110c07334002acccfe333000afffffde0e4453febbbbc2c8747e8a01a6cbe0000f96362419feff00b6c1f17c1c8e80080108e38a38835ec6df45391e777780378888803300000003b00000003b950c8419e (by decide +kernel)
theorem h11_4 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_4 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(16,0xa9876543201),(118,0xa9867543210),(152,0xa8976543210)] 3 b11_4_0)
abbrev t11_5 : Nat := 0xc7003f003f0438043803c003c003c0070007000700
abbrev c11_5 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_5 hosts12
def b11_5_0 := c11_5 65 0x12684a971352ec2a5d952540a4a3153474a67b0664da9a3152e28a3b654bb22838d531f26ceb0e52eab09b361ac6c2ecd8359b343361a6a0e41ce3729d0d9c89ca77361789355ce52e1ca0c561d87282d25412a8613d37c781ac8f44622834ac074a42a4e4980aa5861f74818f10695b74959cb5656b28def85ad2d396c4b48da53d030ec0ff80eb0746c21e1 0x2000000000000338000000000001943c03c000bbbccbcffb910e7778c7fffffff4c00065fe8015e0e99999dffa003de21c5fbe09ddc879a063ffe0020580017e001805fa80018fffffffe788918c000000000000cbffffffffc220657fe8000008717f9647dbffedc2673bbc26669bc5b7fffe8f780017eb2050ade32930bfc3c4003df461017fe81986ee99f7ed03ef1100bbbe09dda21de665021a2200020a636ff0fffffefb3284ffefc443400cf0de1f32dede2fb221ccd252d2d96fe9195e6997682a151dfe800ca63becb30c971861ffe208a5e098dffffa21c0005f8007dd5c8805b0fff40532f00c2388a69588444c74f0814e65f75866699980004f12a5556f005330000521ef0fde200a61ffffc010421dddfda12dccd2aaa1985729ef000083ffbc000104c0000000028fde3021eef0ae6117be4b7652fe738000008e614d0ad22380003fceb87f88450d0ee2ee11e3fbe0189877e8198001400d45c3dc189a3b8419ee1704fae305cd6450000000733340001b88cc0001d880000039950c8419e (by decide +kernel)
theorem h11_5 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_5 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(33,0xa9876543120),(16,0xa9876543201),(118,0xa9867543210),(152,0xa8976543210)] 2 b11_5_0)
abbrev t11_6 : Nat := 0xcf003f003f0430043003c003c00700070007000700
abbrev c11_6 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_6 hosts12
def b11_6_0 := c11_6 21 0x53408a0e34d8699b35b56100729d1cc37818d2b09808fce29a54d626933423e41d02fc0746821c1 0x68780780000001ac00007f8000001ac41f6225e439a67c500b2c8ef044d33fffcf3c0088c60e22a677ffde33d4286ed317dd61110eeef0002abbbc4444000aea5b97e7e5972f86987288849e021fe0dff7ff05bbc43c41b9c2fc419c0019dd1e09c0017e6d82c6b22880000039950c8419e (by decide +kernel)
theorem h11_6 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_6 := growS level12 (certifyS [(50,0xa9876542310),(33,0xa9876543120),(16,0xa9876543201),(118,0xa9867543210),(84,0xa9876453210),(152,0xa8976543210)] 2 b11_6_0)
abbrev t11_7 : Nat := 0x1c3003f043c043c043c03c003c003c003c006000600
abbrev c11_7 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_7 hosts12
def b11_7_0 := c11_7 49 0x4b71e96ea5320d264194ce1a99a85321a263c92fae299bc954352a8854c86a729b8e0f21ca54561ea7280958881ca034b754729bd585217d8b2fb187294ce53b9c1ec3ea3c781a617426171701506fc70f40689f74879a5d72e2371998e4d566b31539883fe01a1f1 0x8000000000001970f1ef00021de34bf40110eef3cbeb7287cefbb7065fe0005ddde25b92af0c555a50c2fcffe3eedc62fc92218c0a05031c93912de1632994657dbd44449b34c000000000000ce3ffc7bffdc00c77a1ee100086f33a502edfff88031a1be60001022617fffe90ef0017c68b7807441b8cad7488b044648c6ffffd2eef002fbffde9a210006170010e00090032bffff4bbbc00bfd05bc7a222c065df8877ffda80c3699bbe87ef5c65aa8007782162632c05dc00012c636df0c51b54ebd9e6699980004f114aeeef00a2000000c7775a08888057139eef00092197fe66800550000003399a3c665de15c453febbbbc2c8730ff112174bedd31df1e124b2b130cee211601c8e7ff00008e38df883572e42e0dffb68e6908bae37d14e4500000007200000003d950c8419e (by decide +kernel)
theorem h11_7 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_7 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(135,0xa9786543210),(118,0xa9867543210),(16,0xa9876543201)] 3 b11_7_0)
abbrev t11_8 : Nat := 0x1c7003f04380438043803c003c003c0060006000600
abbrev c11_8 := certify 9 P 0xf81f03e07c0f81f0167 11 t11_8 hosts12
def b11_8_0 := c11_8 13 0x561d899be133551e06986491c298660d9e92d4368584e3e81d 0x22d24cd9dfa844d6bd4000bba01cc73654da862e75ad62275dde0014790f8ef080057044b3bafbc2aa53af5e34764be0fef00c79083afefff0c75aa609348a00000007661d88419f (by decide +kernel)
theorem h11_8 : Good 17 9 P 0xf81f03e07c0f81f0167 11 t11_8 := growS level12 (certifyS [(135,0xa9786543210),(118,0xa9867543210),(33,0xa9876543120),(16,0xa9876543201),(84,0xa9876453210),(67,0xa9876534210),(0xa9857463,0x9a543876210)] 2 b11_8_0)
def hosts11 : List Nat := [t11_0,t11_1,t11_2,t11_3,t11_4,t11_5,t11_6,t11_7,t11_8]
theorem level11 : ∀ h∈hosts11, Good 17 9 P 0xf81f03e07c0f81f0167 11 h := by
  intro h hh
  simp only [hosts11,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h11_0
  · exact h11_1
  · exact h11_2
  · exact h11_3
  · exact h11_4
  · exact h11_5
  · exact h11_6
  · exact h11_7
  · exact h11_8

abbrev t10_0 : Nat := 0x3f003f003f003f03c003c003c003c003c003c0
abbrev c10_0 := certify 9 P 0xf81f03e07c0f81f0167 10 t10_0 hosts11
def b10_0_0 := c10_0 35 0x30658ef18c19f3bcab6c7188a8db376237b6d0188f0db43623db8f09bc20f0374bc3a5fb8f2dbc32ddf571d3b8f39bc38dda471ab1de618344e3d73d0fff1d67d37d2fd1fd 0x44340000009bfbbcc000000b621a0000004dfdde60000005b0e00000022ffef20000002d87000000117ff7900000016c380000008bffbc8000000b687bbfffffd8b6f0880000051678000000eed1c06d3994f110eeef0002accd1f332ef0aee14310369deb7c00000077ffc043ddde2bb40000007f0000ef08888b7c00000077ffc04eeeef2bb40000007f0001d88883965dde0000004f9e0b95fc46a2022013ed8df453916668000371330000722000000e40000018800000039950c8419e (by decide +kernel)
theorem h10_0 : Good 17 9 P 0xf81f03e07c0f81f0167 10 t10_0 := growS level11 (certifyS [(84,0x9876453210),(67,0x9876534210),(50,0x9876542310),(33,0x9876543120),(16,0x9876543201),(152,0x8976543210),(135,0x9786543210)] 5 b10_0_0)
def hosts10 : List Nat := [t10_0]
theorem level10 : ∀ h∈hosts10, Good 17 9 P 0xf81f03e07c0f81f0167 10 h := by
  intro h hh
  simp only [hosts10,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h10_0


theorem table : ∀ i j : Fin 10, bit t10_0 i.val j.val=true ∨
    (i.val < 6 ∧ j.val < 6) ∨ (6 ≤ i.val ∧ 6 ≤ j.val) := by decide

abbrev P65 : Nat := 0x3e07c0f81f03e07c0

theorem pairIn : ∀ i j : Fin 11, i.val < 6 → j.val < 6 → P65.testBit (i.val*11+j.val)=false := by decide
theorem pairOut : ∀ i j : Fin 11, 6 ≤ i.val → 6 ≤ j.val → P65.testBit (i.val*11+j.val)=false := by decide

theorem part_indep {C : SimpleGraph (Fin 17)} {g : Fin 11 ↪ Fin 17} (p : Fin 11 → Prop) [DecidablePred p]
    (free : ∀ i j, i<j → P65.testBit (i.val*11+j.val)=false → ¬ C.Adj (g i) (g j))
    (inside : ∀ i j : Fin 11, p i → p j → P65.testBit (i.val*11+j.val)=false) :
    C.IsIndepSet (((Finset.univ.filter p).map g : Finset (Fin 17)) : Set (Fin 17)) := by
  intro x hx y hy ne
  simp only [Finset.coe_map,Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_image,Set.mem_setOf_eq] at hx hy
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  have ij : i ≠ j := fun e => ne (congrArg g e)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ij) with lt | gt
  · exact free i j lt (inside i j hi hj)
  · exact fun adj => free j i gt (inside j i hj hi) adj.symm

end OMA.TriangleCover

open OMA.TriangleCover in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro C ht _ alpha ha hb pair
  have done : Found 9 P C ∨ Found 7 0 C ∨ Found 11 P65 C := h10_0 C ht (Fin.castLEEmb (by decide : 10 ≤ 17)) (by
    intro i j adj
    rcases table i j with h | ⟨x,y⟩ | ⟨x,y⟩
    · exact h
    · exact absurd adj (ha _ _ x y)
    · exact absurd adj (hb _ _ x i.isLt y j.isLt))
  rcases done with found | ⟨g,free⟩ | ⟨g,free⟩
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
  · exfalso
    apply pair ((Finset.univ.filter fun i : Fin 11 => i.val < 6).map g)
      ((Finset.univ.filter fun i : Fin 11 => 6 ≤ i.val).map g)
      (by rw [Finset.card_map]; decide) (by rw [Finset.card_map]; decide)
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,e⟩ := hy
      have := g.injective e
      subst this
      omega
    · exact part_indep _ free fun i j hi hj => pairIn i j hi hj
    · exact part_indep _ free fun i j hi hj => pairOut i j hi hj
