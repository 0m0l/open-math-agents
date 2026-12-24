import OMAStatements.S_mo_354905

namespace OMA.S_mo_354905

open Primrec Encodable Denumerable

private abbrev Eval := ℕ × ℕ × ℕ → Option ℕ
-- The first list stores remaining candidate programs. The second stores one
-- diagonal value for each completed batch, indexed by its test input.
private abbrev State := List ℕ × List ℕ

private def count (d : ℕ) : ℕ := 2 ^ (d + 1) - 1

private theorem prPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem prCount : Primrec count :=
  nat_sub.comp (prPow.comp (const 2) succ) (const 1)

private def peak (E : Eval) (s x : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun m p => max m ((E (s, p, x)).getD 0)) 0

private theorem prPeak (E : Eval) (hE : Primrec E) :
    Primrec (fun a : (ℕ × ℕ) × List ℕ => peak E a.1.1 a.1.2 a.2) := by
  exact list_foldl snd (const 0) ((nat_max.comp (fst.comp snd)
    (option_getD_default.comp (hE.comp ((fst.comp (fst.comp fst)).pair
      ((snd.comp snd).pair (snd.comp (fst.comp fst))))))).to₂)

private theorem lePeak (E : Eval) (s x : ℕ) (L : List ℕ)
    {p v : ℕ} (hp : p ∈ L) (hv : E (s, p, x) = some v) : v ≤ peak E s x L := by
  have go (initial : ℕ) (L : List ℕ) :
      initial ≤ L.foldl (fun m p => max m ((E (s, p, x)).getD 0)) initial ∧
      (p ∈ L → v ≤ L.foldl (fun m p => max m ((E (s, p, x)).getD 0)) initial) := by
    induction L generalizing initial with
    | nil => simp
    | cons a l ih =>
      let m := max initial ((E (s, a, x)).getD 0)
      have h := ih m
      change initial ≤ l.foldl _ m ∧ (p ∈ a :: l → v ≤ l.foldl _ m)
      refine ⟨(le_max_left _ _).trans h.1, fun hpa => ?_⟩
      rcases List.mem_cons.mp hpa with rfl | hpl
      · have hv₀ : v ≤ m := by simp [m, hv]
        exact hv₀.trans h.1
      · exact h.2 hpl
  exact (go 0 L).2 hp

private def ready (E : Eval) (s x : ℕ) (L : List ℕ) : List ℕ :=
  L.filter fun p => (E (s, p, x)).isSome

private def rest (E : Eval) (s x : ℕ) (L : List ℕ) : List ℕ :=
  L.filter fun p => !(E (s, p, x)).isSome

private theorem prReady (E : Eval) (hE : Primrec E) :
    Primrec (fun a : (ℕ × ℕ) × List ℕ => ready E a.1.1 a.1.2 a.2) := by
  simpa only [ready, Bool.decide_eq_true] using (PrimrecRel.listFilter (R := fun p (a : ℕ × ℕ) => (E (a.1, p, a.2)).isSome = true)
    (Primrec.eq.comp (option_isSome.comp (hE.comp ((fst.comp snd).pair
      (fst.pair (snd.comp snd))))) (const true))).comp snd fst

private theorem prRest (E : Eval) (hE : Primrec E) :
    Primrec (fun a : (ℕ × ℕ) × List ℕ => rest E a.1.1 a.1.2 a.2) := by
  simpa only [rest, Bool.decide_eq_true] using (PrimrecRel.listFilter (R := fun p (a : ℕ × ℕ) => (!(E (a.1, p, a.2)).isSome) = true)
    (Primrec.eq.comp ((Primrec.dom_bool Bool.not).comp
      (option_isSome.comp (hE.comp ((fst.comp snd).pair (fst.pair (snd.comp snd))))))
      (const true))).comp snd fst

-- A successful tick eliminates every currently ready program on the next
-- test input. A tick with too few ready programs leaves the state unchanged.
private def tick (E : Eval) (k s : ℕ) (a : State) : State :=
  let j := a.2.length
  let R := ready E s j a.1
  if k ≤ R.length then
    (rest E s j a.1, a.2 ++ [peak E s j R + 1])
  else a

private theorem prTick (E : Eval) (hE : Primrec E) :
    Primrec (fun a : ℕ × ℕ × State => tick E a.1 a.2.1 a.2.2) := by
  let t : ℕ × ℕ × State → (ℕ × ℕ) × List ℕ :=
    fun a => ((a.2.1, a.2.2.2.length), a.2.2.1)
  have ht : Primrec t :=
    ((fst.comp snd).pair (list_length.comp (snd.comp (snd.comp snd)))).pair
      (fst.comp (snd.comp snd))
  have hR := (prReady E hE).comp ht
  have hP := (prPeak E hE).comp ((fst.comp ht).pair hR)
  exact ite (nat_le.comp fst (list_length.comp hR))
    (((prRest E hE).comp ht).pair (list_concat.comp (snd.comp (snd.comp snd))
      (succ.comp hP))) (snd.comp snd)

private def stage (E : Eval) (d k : ℕ) : ℕ → State
  | 0 => (List.range (count d), [])
  | s + 1 => tick E k s (stage E d k s)

private theorem prStage (E : Eval) (hE : Primrec E) :
    Primrec (fun a : (ℕ × ℕ) × ℕ => stage E a.1.1 a.1.2 a.2) := by
  apply Primrec₂.of_eq (g := fun (a : ℕ × ℕ) s => stage E a.1 a.2 s)
  · exact (nat_rec (f := fun a : ℕ × ℕ => (List.range (count a.1), []))
    ((list_range.comp (prCount.comp fst)).pair (const []))
    ((prTick E hE).comp ((snd.comp fst).pair snd)).to₂)
  · intro a s
    induction s with
    | zero => rfl
    | succ s ih => exact congrArg (tick E a.2 s) ih

-- If batch j ever completes, this program is total and defeats every
-- program removed by that batch at input j.
private def witnessA (E : Eval) (d k j x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun s => if x = j then (stage E d k s).2[j]? else some 0

private theorem prWitnessA (E : Eval) (hE : Primrec E) :
    Partrec (fun a : (ℕ × ℕ) × ℕ × ℕ => witnessA E a.1.1 a.1.2 a.2.1 a.2.2) := by
  apply Partrec.rfindOpt
  have h := (prStage E hE).comp ((fst.comp fst).pair snd :
    Primrec (fun a : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => (a.1.1, a.2)))
  exact (ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (fst.comp (snd.comp fst)))
    (list_getElem?.comp (snd.comp h) (fst.comp (snd.comp fst))) (const (some 0))).to_comp

private def prefixReady (E : Eval) (s x : ℕ) (L : List ℕ) : List ℕ :=
  L.filter fun p => (List.range (x + 1)).all fun y => (E (s, p, y)).isSome

private theorem prPrefixReady (E : Eval) (hE : Primrec E) :
    Primrec (fun a : (ℕ × ℕ) × List ℕ => prefixReady E a.1.1 a.1.2 a.2) := by
  let P (p : ℕ) (a : ℕ × ℕ) : Prop :=
    ∀ y < a.2 + 1, (E (a.1, p, y)).isSome = true
  have he : PrimrecRel (fun (y : ℕ) (b : ℕ × ℕ) => (E (b.1, b.2, y)).isSome = true) :=
    Primrec.eq.comp (option_isSome.comp (hE.comp ((fst.comp snd).pair
      ((snd.comp snd).pair fst)))) (const true)
  have hP : PrimrecRel P := (he.forall_mem_list.comp
    (list_range.comp (succ.comp (snd.comp snd)))
    ((fst.comp snd).pair fst)).of_eq (by simp [P])
  refine (hP.listFilter.comp snd fst).of_eq ?_
  intro a
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp [P, List.all_eq_true]

-- A count of total programs guarantees termination. At a sufficiently
-- large input, every partial program has a missing value in the prefix.
private def waitPrefix (E : Eval) (L : List ℕ) (t x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun s =>
    let R := prefixReady E s x L
    if t ≤ R.length then some (peak E s x R + 1) else none

private theorem prWaitPrefix (E : Eval) (hE : Primrec E) :
    Partrec (fun a : List ℕ × ℕ × ℕ => waitPrefix E a.1 a.2.1 a.2.2) := by
  apply Partrec.rfindOpt
  let T : (List ℕ × ℕ × ℕ) × ℕ → ℕ × ℕ := fun a => (a.2, a.1.2.2)
  have hT : Primrec T := snd.pair (snd.comp (snd.comp fst))
  have hR := (prPrefixReady E hE).comp (hT.pair (fst.comp fst))
  have hP := (prPeak E hE).comp (hT.pair hR)
  exact (ite (nat_le.comp (fst.comp (snd.comp fst)) (list_length.comp hR))
    (option_some.comp (succ.comp hP)) (const none)).to_comp

private theorem tickLists (E : Eval) (k s : ℕ) (a : State) :
    List.Sublist (tick E k s a).1 a.1 ∧ List.IsPrefix a.2 (tick E k s a).2 := by
  unfold tick
  dsimp only
  split
  · exact ⟨List.filter_sublist, List.prefix_append _ _⟩
  · exact ⟨List.Sublist.refl _, List.prefix_refl _⟩

private theorem stageLists (E : Eval) (d k : ℕ) {s t : ℕ} (hst : s ≤ t) :
    List.Sublist (stage E d k t).1 (stage E d k s).1 ∧
      List.IsPrefix (stage E d k s).2 (stage E d k t).2 := by
  induction hst with
  | refl => exact ⟨List.Sublist.refl _, List.prefix_refl _⟩
  | @step t _ ih =>
    have h := tickLists E k t (stage E d k t)
    exact ⟨h.1.trans ih.1, ih.2.trans h.2⟩

private theorem stageBudget (E : Eval) (d k s : ℕ) :
    (stage E d k s).1.length + k * (stage E d k s).2.length ≤ count d := by
  induction s with
  | zero => simp [stage]
  | succ s ih =>
    rw [stage]
    let a := stage E d k s
    have hsplit : (ready E s a.2.length a.1).length +
        (rest E s a.2.length a.1).length = a.1.length := by
      have partition (L : List ℕ) (P : ℕ → Bool) :
          (L.filter P).length + (L.filter (fun p => !P p)).length = L.length := by
        induction L with
        | nil => simp
        | cons p L ih =>
          cases hp : P p <;> simp [hp] <;> omega
      exact partition a.1 _
    change a.1.length + k * a.2.length ≤ count d at ih
    change (tick E k s a).1.length + k * (tick E k s a).2.length ≤ count d
    unfold tick
    dsimp only
    split
    · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
      omega
    · exact ih

private theorem stableStage (E : Eval) (d k : ℕ) (hk : 0 < k) :
    ∃ b, ∀ s ≥ b, stage E d k s = stage E d k b := by
  let H := fun s => (stage E d k s).2.length
  have hb : BddAbove (Set.range H) := by
    refine ⟨count d, ?_⟩
    rintro n ⟨s, rfl⟩
    have h := stageBudget E d k s
    exact (Nat.le_mul_of_pos_left _ hk).trans ((Nat.le_add_left _ _).trans h)
  obtain ⟨_, ⟨b, rfl⟩, hm⟩ :=
    hb.exists_isGreatest_of_nonempty (Set.range_nonempty H)
  refine ⟨b, fun s hbs => ?_⟩
  have ha : ∀ i ≥ b, (stage E d k i).2.length = H b := by
    intro i hi
    exact le_antisymm (hm (Set.mem_range_self i)) (stageLists E d k hi).2.sublist.length_le
  have hs : ∀ i ≥ b, stage E d k (i + 1) = stage E d k i := by
    intro i hi
    have hlen := (ha _ (hi.trans (Nat.le_succ i))).trans (ha _ hi).symm
    rw [stage] at hlen ⊢
    unfold tick at hlen ⊢
    dsimp only at hlen ⊢
    split at hlen
    · simp at hlen
    · simp only [if_neg ‹_›]
  induction hbs with
  | refl => rfl
  | @step s hbs ih => exact (hs s hbs).trans ih

private theorem listBound {α : Type*} (L : List α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ L, ∃ n, P a n) :
    ∃ n, ∀ a ∈ L, ∃ j ≤ n, P a j := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨s, hs⟩ := h a (by simp)
    obtain ⟨t, ht⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨max s t, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨s, le_max_left _ _, hs⟩
    · obtain ⟨u, hu, hP⟩ := ht b hb
      exact ⟨u, hu.trans (le_max_right _ _), hP⟩

private def total (U : Machine) (p : ℕ) : Prop := ∀ x, (U p x).Dom

open Classical in
private noncomputable def totals (U : Machine) (L : List ℕ) : List ℕ :=
  L.filter fun p => decide (total U p)

private theorem memTotals {U : Machine} {L : List ℕ} {p : ℕ} :
    p ∈ totals U L ↔ p ∈ L ∧ total U p := by
  classical
  simp [totals]

private structure Simulates (E : Eval) (U : Machine) : Prop where
  sound : ∀ {s p x v}, E (s, p, x) = some v → U p x = Part.some v
  complete : ∀ {p x v}, U p x = Part.some v → ∃ s, E (s, p, x) = some v
  mono : ∀ {s t p x v}, s ≤ t → E (s, p, x) = some v → E (t, p, x) = some v

private theorem simulator (U : Machine) (hU : Partrec₂ U) :
    ∃ E : Eval, Primrec E ∧ Simulates E U := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec₂.unpaired'.mpr hU)
  let E : Eval := fun a => c.evaln a.1 (Nat.pair a.2.1 a.2.2)
  have hc' (p x : ℕ) : c.eval (Nat.pair p x) = U p x := by
    simpa [Nat.unpaired] using congrFun hc (Nat.pair p x)
  refine ⟨E, Nat.Partrec.Code.primrec_evaln.comp
    ((fst.pair (const c)).pair (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))),
    ⟨?_, ?_, ?_⟩⟩
  · intro s p x v h
    apply Part.eq_some_iff.mpr
    rw [← hc']
    exact Nat.Partrec.Code.evaln_sound h
  · intro p x v h
    rw [← hc'] at h
    exact Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp h)
  · exact fun hst h => Nat.Partrec.Code.evaln_mono hst h

private theorem allAtStage {E : Eval} {U : Machine} (hE : Simulates E U)
    (T : List ℕ) (ht : ∀ p ∈ T, total U p) (x : ℕ) :
    ∃ b, ∀ s ≥ b, ∀ p ∈ T, ∀ y ≤ x, (E (s, p, y)).isSome = true := by
  have hx (p : ℕ) (hp : p ∈ T) (y : ℕ) :
      ∃ s, ∃ v, E (s, p, y) = some v := by
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp (ht p hp y)
    obtain ⟨s, hs⟩ := hE.complete (Part.eq_some_iff.mpr hv)
    exact ⟨s, v, hs⟩
  obtain ⟨b, hb⟩ := listBound T (fun p n => ∀ y ≤ x, ∃ j ≤ n, ∃ v, E (j, p, y) = some v)
    (fun p hp => by
      obtain ⟨n, hn⟩ := listBound (List.range (x+1)) (fun y s => ∃ v, E (s, p, y) = some v)
        (fun y _ => hx p hp y)
      exact ⟨n, fun y hy => hn y (List.mem_range.mpr (by omega))⟩)
  refine ⟨b, ?_⟩
  intro s hs p hp y hy
  obtain ⟨n, hn, hp'⟩ := hb p hp
  obtain ⟨j, hj, v, hv⟩ := hp' y hy
  simp [hE.mono (hj.trans (hn.trans hs)) hv]

private theorem prefixMem {E : Eval} {s x : ℕ} {L : List ℕ} {p : ℕ} :
    p ∈ prefixReady E s x L ↔ p ∈ L ∧ ∀ y ≤ x, (E (s, p, y)).isSome = true := by
  simp only [prefixReady, List.mem_filter, List.all_eq_true, List.mem_range, Nat.lt_succ_iff]

private theorem prefixHalts {E : Eval} {U : Machine} (hE : Simulates E U)
    {T L : List ℕ} (hsub : T ⊆ L) (hnd : T.Nodup) (ht : ∀ p ∈ T, total U p)
    (x : ℕ) : (waitPrefix E L T.length x).Dom := by
  obtain ⟨s, hs⟩ := allAtStage hE T ht x
  have hle : T.length ≤ (prefixReady E s x L).length :=
    hnd.length_le_of_subset (fun p hp => prefixMem.mpr ⟨hsub hp, hs s le_rfl p hp⟩)
  exact Nat.rfindOpt_dom.mpr ⟨s, peak E s x (prefixReady E s x L) + 1, by simp [hle]⟩

private theorem prefixCutoff (U : Machine) (L : List ℕ) :
    ∃ b, ∀ p ∈ L, ¬ total U p → ∃ y ≤ b, ¬ (U p y).Dom := by
  classical
  obtain ⟨b, hb⟩ := listBound (L.filter (fun p => decide (¬ total U p)))
    (fun p y => ¬ (U p y).Dom) (fun p hp => by
      have hn : ¬ total U p := by simpa using (List.mem_filter.mp hp).2
      exact not_forall.mp hn)
  exact ⟨b, fun p hp hn => hb p (List.mem_filter.mpr ⟨hp, by simp [hn]⟩)⟩

private theorem prefixBeats {E : Eval} {U : Machine} (hE : Simulates E U)
    {L : List ℕ} {b x : ℕ} (hbx : b ≤ x)
    (hb : ∀ p ∈ L, ¬ total U p → ∃ y ≤ b, ¬ (U p y).Dom)
    {p : ℕ} (hp : p ∈ totals U L) {v w : ℕ} (hv : U p x = Part.some v)
    (hw : w ∈ waitPrefix E L (totals U L).length x) : v < w := by
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hw
  let R := prefixReady E s x L
  change w ∈ (if (totals U L).length ≤ R.length then some (peak E s x R + 1) else none) at hs
  by_cases hle : (totals U L).length ≤ R.length
  · have hw' : w = peak E s x R + 1 := by simpa [hle, eq_comm] using hs
    classical
    have hfil : (R.filter fun q => decide (total U q)) = R := by
      apply List.filter_eq_self.mpr
      intro q hq
      by_cases hn : total U q
      · simp [hn]
      exfalso
      obtain ⟨hqL, hq⟩ := prefixMem.mp hq
      obtain ⟨y, hy, hny⟩ := hb q hqL hn
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hq y (hy.trans hbx))
      exact hny (by simp [hE.sound (show E (s, q, y) = some z by simpa using hz)])
    have hsub : List.Sublist R (totals U L) := by
      rw [← hfil]
      exact List.filter_sublist.filter _
    have heq := hsub.eq_of_length_le hle
    have hpR : p ∈ R := heq ▸ hp
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((prefixMem.mp hpR).2 x le_rfl)
    have he : v' = v := Part.mem_unique (Part.eq_some_iff.mp (hE.sound (by simpa using hv')))
      (Part.eq_some_iff.mp hv)
    have hpeak := lePeak E s x R hpR (show E (s, p, x) = some v' by simpa using hv')
    omega
  · simp [hle] at hs

private theorem shortIff (d p : ℕ) : short d p ↔ p + 1 < 2 ^ (d + 1) := by
  unfold short
  omega

private theorem shortMono {a b p : ℕ} (hab : a ≤ b) (h : short a p) : short b p :=
  (shortIff b p).mpr ((shortIff a p).mp h |>.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem prLog : Primrec Nat.log2 := by
  have hpow : PrimrecRel (fun (v i : ℕ) => 2 ^ i ≤ v) :=
    nat_le.comp (prPow.comp (const 2) (snd : Primrec (Prod.snd : ℕ × ℕ → ℕ))) fst
  refine (nat_findGreatest Primrec.id hpow).of_eq ?_
  intro v
  by_cases hv : v = 0
  · subst v
    rfl
  · have hself : 2 ^ v.log2 ≤ v := Nat.log2_self_le hv
    have hlo := Nat.le_findGreatest (P := fun i => 2 ^ i ≤ v) (Nat.log2_le_self v) hself
    have hhi := Nat.findGreatest_spec (P := fun i => 2 ^ i ≤ v) (Nat.log2_le_self v) hself
    exact le_antisymm ((Nat.le_log2 hv).mpr hhi) hlo

-- The trailing zeros of p + 1 store the unary header. After dropping the
-- zeros and their delimiter, the highest bit of the payload marks its width.
private def pack (r y : ℕ) : ℕ := 2 ^ r * (2 * y + 1) - 1

private def header (p : ℕ) : ℕ :=
  (p + 1).findGreatest (fun r => (p + 1) % 2 ^ r = 0)

private def payload (p : ℕ) : ℕ := (p + 1) / 2 ^ header p / 2

private theorem prHeader : Primrec header :=
  nat_findGreatest succ (Primrec.eq.comp
    (nat_mod.comp (succ.comp fst) (prPow.comp (const 2) snd)) (const 0))

private theorem prPayload : Primrec payload :=
  nat_div.comp (nat_div.comp succ (prPow.comp (const 2) prHeader)) (const 2)

private theorem packSucc (r y : ℕ) : pack r y + 1 = 2 ^ r * (2 * y + 1) := by
  unfold pack
  have h : 0 < (2 : ℕ) ^ r * (2 * y + 1) := by positivity
  omega

private theorem headerPack (r y : ℕ) : header (pack r y) = r := by
  unfold header
  rw [packSucc]
  have hr : r ≤ 2 ^ r * (2 * y + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine Nat.findGreatest_eq_iff.mpr ⟨hr, fun _ => by simp, fun j hj _ hjmod => ?_⟩
  have hpower : (2 : ℕ) ^ (r + 1) ∣ 2 ^ r * (2 * y + 1) :=
    (Nat.pow_dvd_pow 2 (show r + 1 ≤ j by omega)).trans (Nat.dvd_of_mod_eq_zero hjmod)
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ r ≠ 0)] at hpower
  have := Nat.mod_eq_zero_of_dvd hpower
  omega

private theorem payloadPack (r y : ℕ) : payload (pack r y) = y := by
  rw [payload, headerPack, packSucc, Nat.mul_div_cancel_left _ (by positivity)]
  omega

private theorem packShort (r y d : ℕ) (h : y < 2 ^ (d + 1)) :
    short (r + d + 1) (pack r y) := by
  rw [shortIff, packSucc]
  have hlt : 2 * y + 1 < 2 ^ (d + 2) := by rw [Nat.two_pow_succ]; omega
  convert Nat.mul_lt_mul_of_pos_left hlt (show 0 < (2 : ℕ) ^ r by positivity) using 1
  rw [← pow_add]
  congr 1

private def pad (n a : ℕ) : ℕ := 2 ^ n + a

private theorem logPad (n a : ℕ) (ha : a < 2 ^ n) : (pad n a).log2 = n := by
  apply (Nat.log2_eq_iff (by unfold pad; positivity)).mpr
  constructor
  · simp [pad]
  · rw [Nat.two_pow_succ]
    exact Nat.add_lt_add_left ha _

private def parameters (p : ℕ) : ℕ × ℕ × ℕ :=
  let r := header p
  let y := payload p
  let n := y.log2
  (n + 2 * r, 2 ^ (2 * r + 1), y - 2 ^ n)

private def machineA (E : Eval) : Machine := fun p x =>
  let a := parameters p
  witnessA E a.1 a.2.1 a.2.2 x

private def machineB (E : Eval) : Machine := fun p x =>
  let a := parameters p
  waitPrefix E (stage E a.1 a.2.1 x).1 a.2.2 x

private theorem prParameters : Primrec parameters := by
  have h₂ := nat_mul.comp (const 2) prHeader
  have hn := prLog.comp prPayload
  exact (nat_add.comp hn h₂).pair
    ((prPow.comp (const 2) (succ.comp h₂)).pair (nat_sub.comp prPayload (prPow.comp (const 2) hn)))

set_option maxHeartbeats 1000000 in
private theorem partMachineA (E : Eval) (hE : Primrec E) : Partrec₂ (machineA E) := by
  have h := prParameters.comp (fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hsplit : Primrec (fun a : ℕ × ℕ =>
      (((parameters a.1).1, (parameters a.1).2.1), ((parameters a.1).2.2, a.2))) :=
    ((fst.comp h).pair (fst.comp (snd.comp h))).pair ((snd.comp (snd.comp h)).pair snd)
  exact (prWitnessA E hE).comp hsplit.to_comp

set_option maxHeartbeats 1000000 in
private theorem partMachineB (E : Eval) (hE : Primrec E) : Partrec₂ (machineB E) := by
  have h := prParameters.comp (fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  have hsplit : Primrec (fun a : ℕ × ℕ =>
      (((parameters a.1).1, (parameters a.1).2.1), a.2)) :=
    ((fst.comp h).pair (fst.comp (snd.comp h))).pair snd
  have hs := (prStage E hE).comp hsplit
  have hinput : Primrec (fun a : ℕ × ℕ =>
      ((stage E (parameters a.1).1 (parameters a.1).2.1 a.2).1, (parameters a.1).2.2, a.2)) :=
    (fst.comp hs).pair ((snd.comp (snd.comp h)).pair snd)
  exact (prWaitPrefix E hE).comp hinput.to_comp

private theorem machineAPack (E : Eval) (r n j x : ℕ) (hj : j < 2 ^ n) :
    machineA E (pack r (pad n j)) x = witnessA E (n + 2 * r) (2 ^ (2 * r + 1)) j x := by
  simp only [machineA, parameters, headerPack, payloadPack, logPad n j hj]
  simp [pad]

private theorem machineBPack (E : Eval) (r n t x : ℕ) (ht : t < 2 ^ n) :
    machineB E (pack r (pad n t)) x =
      waitPrefix E (stage E (n + 2 * r) (2 ^ (2 * r + 1)) x).1 t x := by
  simp only [machineB, parameters, headerPack, payloadPack, logPad n t ht]
  simp [pad]

private def standard : Machine := fun p x =>
  (ofNat Nat.Partrec.Code (header p)).eval (Nat.pair (payload p) x)

private theorem standardOptimal : optimal standard := by
  refine ⟨?_, ?_⟩
  · exact Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp (prHeader.comp fst)).to_comp
      (Primrec₂.natPair.comp (prPayload.comp fst) snd).to_comp
  · intro V hV
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec₂.unpaired'.mpr hV)
    refine ⟨encode c + 1, fun p => ⟨pack (encode c) p, fun d hd => ?_, ?_⟩⟩
    · apply shortMono (b := d + (encode c + 1)) (a := encode c + d + 1) (by omega)
      exact packShort _ _ _ (lt_of_le_of_lt (Nat.le_succ p) ((shortIff d p).mp hd))
    · funext x
      simpa [standard, headerPack, payloadPack, Nat.unpaired] using
        congrFun hc (Nat.pair p x)

private theorem compileTotal {U V : Machine} {a d p : ℕ}
    (compile : ∀ p, ∃ q, (∀ d, short d p → short (d + a) q) ∧ U q = V p)
    (hp : short d p) (hV : ∀ x, (V p x).Dom) :
    ∃ f, hasComplexity U (d + a) f ∧ ∀ x, V p x = Part.some (f x) := by
  obtain ⟨q, hq, hUV⟩ := compile p
  let f x := (V p x).get (hV x)
  have hf x : V p x = Part.some (f x) := Part.eq_some_iff.mpr (Part.get_mem (hV x))
  exact ⟨f, ⟨q, hq d hp, fun x => (congrFun hUV x).trans (hf x)⟩, hf⟩

private theorem complexityMono {U : Machine} {d D : ℕ} {f : ℕ → ℕ}
    (hd : d ≤ D) (hf : hasComplexity U d f) : hasComplexity U D f := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, shortMono hd hp, he⟩

private theorem isTotal {U : Machine} {p : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x, U p x = Part.some (f x)) : total U p := fun x => by simp [hf x]

private theorem removed {E : Eval} {D k p s : ℕ}
    (hp : p < count D) (hn : p ∉ (stage E D k s).1) :
    ∃ t, let a := stage E D k t
      k ≤ (ready E t a.2.length a.1).length ∧ p ∈ ready E t a.2.length a.1 := by
  induction s with
  | zero => exact (hn (List.mem_range.mpr hp)).elim
  | succ s ih =>
    by_cases hm : p ∈ (stage E D k s).1
    · let a := stage E D k s
      change p ∉ (tick E k s a).1 at hn
      by_cases h : k ≤ (ready E s a.2.length a.1).length
      · refine ⟨s, h, List.mem_filter.mpr ⟨hm, ?_⟩⟩
        have hn' : p ∉ rest E s a.2.length a.1 := by simpa only [tick, if_pos h] using hn
        change (E (s, p, a.2.length)).isSome = true
        cases he : E (s, p, a.2.length) with
        | none => exact (hn' (List.mem_filter.mpr ⟨hm, by simp [he]⟩)).elim
        | some v => simp
      · have he : tick E k s a = a := by simp only [tick, if_neg h]
        rw [he] at hn
        exact (hn hm).elim
    · exact ih hm

private theorem outputAt {E : Eval} {D k t : ℕ}
    (h : k ≤ (ready E t (stage E D k t).2.length (stage E D k t).1).length) :
    let a := stage E D k t
    (stage E D k (t + 1)).2[a.2.length]? =
      some (peak E t a.2.length (ready E t a.2.length a.1) + 1) := by
  dsimp only
  rw [stage, tick, if_pos h, List.getElem?_append_right le_rfl]
  simp

private theorem sameOutput {E : Eval} {D k s t j v w : ℕ}
    (hv : (stage E D k s).2[j]? = some v)
    (hw : (stage E D k t).2[j]? = some w) : v = w := by
  have lift {a b : List ℕ} (h : List.IsPrefix a b) {z : ℕ}
      (hz : a[j]? = some z) : b[j]? = some z := by
    obtain ⟨l, rfl⟩ := h
    have hj : j < a.length := by
      by_contra! hn
      rw [List.getElem?_eq_none hn] at hz
      contradiction
    rw [List.getElem?_append_left hj, hz]
  have hs := lift (stageLists E D k (le_max_left s t)).2 hv
  have ht := lift (stageLists E D k (le_max_right s t)).2 hw
  exact Option.some.inj (hs.symm.trans ht)

private theorem witnessAValue {E : Eval} {D k s j v : ℕ}
    (hv : (stage E D k s).2[j]? = some v) (x : ℕ) :
    witnessA E D k j x = Part.some (if x = j then v else 0) := by
  unfold witnessA
  by_cases hx : x = j
  · simp only [if_pos hx]
    have hd : (Nat.rfindOpt (fun t => (stage E D k t).2[j]?)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨s, v, by simp [hv]⟩
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hw
    have hh : (stage E D k t).2[j]? = some w := by simpa [Option.mem_def] using ht
    rw [sameOutput hh hv] at hw
    exact Part.eq_some_iff.mpr hw
  · simp only [if_neg hx]
    apply Part.eq_some_iff.mpr
    exact (Nat.rfindOpt_mono (f := fun _ => some 0)
      (fun {_ _ _} _ h => h)).mpr ⟨0, by simp⟩

private theorem fewRemaining {E : Eval} {U : Machine} (hE : Simulates E U)
    {D k b : ℕ} (hb : ∀ s ≥ b, stage E D k s = stage E D k b) :
    (totals U (stage E D k b).1).length < k := by
  let a := stage E D k b
  let T := totals U a.1
  have hnd : T.Nodup := List.filter_sublist.nodup
    ((stageLists E D k (Nat.zero_le b)).1.nodup (by simpa only [stage] using (List.nodup_range (n := count D))))
  obtain ⟨s, hs⟩ := allAtStage hE T (fun p hp => (memTotals.mp hp).2) a.2.length
  let t := max s b
  have ht : b ≤ t := le_max_right _ _
  have hle : T.length ≤ (ready E t a.2.length a.1).length := by
    apply hnd.length_le_of_subset
    intro p hp
    exact List.mem_filter.mpr ⟨(memTotals.mp hp).1, hs t (le_max_left _ _) p hp _ le_rfl⟩
  by_contra! hn
  have he := hb (t + 1) (ht.trans (Nat.le_succ t))
  change stage E D k (t + 1) = a at he
  rw [stage, show stage E D k t = a from hb _ ht, tick, if_pos (hn.trans hle)] at he
  have hlen := congrArg (fun st : State => st.2.length) he
  simp at hlen

private theorem noPointwise (U : Machine) (hU : optimal U) :
    ¬ (∃ c : ℕ, ∀ d : ℕ, ∃ f : ℕ → ℕ, hasComplexity U (d + c) f ∧
      ∀ g : ℕ → ℕ, hasComplexity U d g → ∀ x : ℕ, g x ≤ f x) := by
  rintro ⟨C, hC⟩
  obtain ⟨E, hpr, hE⟩ := simulator U hU.1
  obtain ⟨a, ca⟩ := hU.2 (machineA E) (partMachineA E hpr)
  obtain ⟨b, cb⟩ := hU.2 (machineB E) (partMachineB E hpr)
  -- The whole candidate list has size k squared minus one. A batch number
  -- and the final number of total survivors both fit in n payload bits.
  let m := max a b
  let r := m + C + 1
  let n := 2 * r + 1
  let d := r + n + 1 + m
  let D := n + 2 * r
  let k := 2 ^ n
  have hD : d + C = D := by dsimp [d, D, r, n]; omega
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨f, hf, hdom⟩ := hC d
  rw [hD] at hf
  obtain ⟨p, hp, hfp⟩ := hf
  have hp' : p < count D := hp
  obtain ⟨s, hs⟩ := stableStage E D k hk
  let L := (stage E D k s).1
  by_cases hm : p ∈ L
  · -- Early stages still contain all the permanent survivors, so the
    -- residual program also terminates on inputs before stabilization.
    let T := totals U L
    have ht : T.length < k := fewRemaining hE hs
    have hpT : p ∈ T := memTotals.mpr ⟨hm, isTotal hfp⟩
    have hnodup : T.Nodup := List.filter_sublist.nodup
      ((stageLists E D k (Nat.zero_le s)).1.nodup (by simpa only [stage] using (List.nodup_range (n := count D))))
    let code := pack r (pad n T.length)
    have hcode : short (r + n + 1) code := packShort r _ n (by
      rw [Nat.two_pow_succ]
      exact Nat.add_lt_add_left ht _)
    have hbEq (x : ℕ) : machineB E code x = waitPrefix E (stage E D k x).1 T.length x :=
      machineBPack E r n T.length x ht
    have hhalt x : (machineB E code x).Dom := by
      rw [hbEq]
      apply prefixHalts hE _ hnodup (fun q hq => (memTotals.mp hq).2)
      intro q hq
      have hqL := (memTotals.mp hq).1
      by_cases hx : s ≤ x
      · simpa [hs x hx, L] using hqL
      · exact (stageLists E D k (by omega : x ≤ s)).1.subset hqL
    obtain ⟨g, hg, heg⟩ := compileTotal cb hcode hhalt
    have hg' : hasComplexity U d g := complexityMono
      (Nat.add_le_add_left (le_max_right a b) (r + n + 1)) hg
    obtain ⟨B, hB⟩ := prefixCutoff U L
    let x := max B s
    have hx : s ≤ x := le_max_right _ _
    have he := heg x
    rw [hbEq, hs x hx] at he
    have hlt : f x < g x :=
      prefixBeats hE (le_max_left B s) hB hpT (hfp x) (Part.eq_some_iff.mp he)
    exact (not_lt_of_ge (hdom g hg' x)) hlt
  · obtain ⟨t, hsuccess, hmem⟩ := removed hp' hm
    let A := stage E D k t
    let j := A.2.length
    let R := ready E t j A.1
    let v := peak E t j R + 1
    have hprod : k * j < k * 2 ^ n := by
      have hle := stageBudget E D k t
      have hD' : D + 1 = n + n := by dsimp [D, n]; omega
      have heq : count D = k * 2 ^ n - 1 := by rw [count, hD', pow_add]
      have hpos : 0 < k * 2 ^ n := by positivity
      dsimp only [j, A]
      omega
    have hj : j < 2 ^ n := lt_of_not_ge (fun h => (not_le_of_gt hprod) (Nat.mul_le_mul_left k h))
    let code := pack r (pad n j)
    have hcode : short (r + n + 1) code := packShort r _ n (by
      rw [Nat.two_pow_succ]
      exact Nat.add_lt_add_left hj _)
    have hv : (stage E D k (t + 1)).2[j]? = some v := outputAt hsuccess
    have haEq (x : ℕ) : machineA E code x = Part.some (if x = j then v else 0) :=
      (machineAPack E r n j x hj).trans (witnessAValue hv x)
    obtain ⟨g, hg, heg⟩ := compileTotal ca hcode (fun x => by simp [haEq])
    have hg' : hasComplexity U d g := complexityMono
      (Nat.add_le_add_left (le_max_left a b) (r + n + 1)) hg
    have hgj : v = g j := by have he := (haEq j).symm.trans (heg j); simpa using he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hmem).2
    have hue : E (t, p, j) = some u := by simpa using hu
    have hfu : f j = u := Part.mem_unique (Part.eq_some_iff.mp (hfp j))
      (Part.eq_some_iff.mp (hE.sound hue))
    have hpeak := lePeak E t j R hmem hue
    have hle := hdom g hg' j
    dsimp only [v] at hgj
    omega

private def eventualParams (p : ℕ) : List ℕ × ℕ :=
  let n := (p + 1).log2
  (List.range (count (n - 1)), p + 1 - 2 ^ n)

private theorem prEventualParams : Primrec eventualParams := by
  have hn : Primrec (fun p : ℕ => (p + 1).log2) := prLog.comp Primrec.succ
  have hL : Primrec (fun p : ℕ => List.range (count ((p + 1).log2 - 1))) :=
    list_range.comp (prCount.comp (nat_sub.comp hn (const 1)))
  have hc : Primrec (fun p : ℕ => p + 1 - 2 ^ (p + 1).log2) :=
    nat_sub.comp Primrec.succ (prPow.comp (const 2) hn)
  exact hL.pair hc

private def eventualMachine (E : Eval) : Machine := fun p x =>
  let a := eventualParams p
  waitPrefix E a.1 a.2 x

set_option maxHeartbeats 3000000 in
private theorem partEventualMachine (E : Eval) (hE : Primrec E) :
    Partrec₂ (eventualMachine E) := by
  let args (a : ℕ × ℕ) : List ℕ × ℕ × ℕ :=
    ((eventualParams a.1).1, (eventualParams a.1).2, a.2)
  have hp : Primrec (fun a : ℕ × ℕ => eventualParams a.1) := prEventualParams.comp fst
  have hc : Primrec (fun a : ℕ × ℕ => (eventualParams a.1).1) := fst.comp hp
  have ht : Primrec (fun a : ℕ × ℕ => (eventualParams a.1).2) := snd.comp hp
  have hargs : Primrec args := hc.pair (ht.pair snd)
  exact Partrec.comp
    (f := fun a : List ℕ × ℕ × ℕ => waitPrefix E a.1 a.2.1 a.2.2)
    (g := args) (prWaitPrefix E hE) hargs.to_comp

end OMA.S_mo_354905

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354905.main) := by
  intro h
  exact OMA.S_mo_354905.noPointwise _ OMA.S_mo_354905.standardOptimal
    (h _ OMA.S_mo_354905.standardOptimal).1
