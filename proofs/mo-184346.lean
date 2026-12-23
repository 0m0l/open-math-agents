import OMAStatements.S_mo_184346

open OMA.S_mo_184346

namespace OMA.P_mo_184346

-- Countable programs for the single-oracle computations.
private inductive Program
  | zero | succ | left | right | query
  | pair (f g : Program) | comp (f g : Program) | prec (f g : Program)
  | search (f : Program)
  deriving Countable, Inhabited

private def iterate (f : Part ℕ) (g : ℕ → ℕ → Part ℕ) : ℕ → Part ℕ
  | 0 => f
  | n + 1 => (iterate f g n).bind (g n)

private def run (o : ℕ →. ℕ) : Program → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => n.unpair.1
  | .right => fun n => n.unpair.2
  | .query => o
  | .pair f g => fun n => (run o f n).bind fun a => (run o g n).map (Nat.pair a)
  | .comp f g => fun n => (run o g n).bind (run o f)
  | .prec f g => fun z =>
      let (a, n) := z.unpair
      iterate (run o f a) (fun y i => run o g (Nat.pair a (Nat.pair y i))) n
  | .search f => fun a =>
      Nat.rfind fun n => (run o f (Nat.pair a n)).map fun m => decide (m = 0)

private theorem run_complete {o f : ℕ →. ℕ} (h : Nat.RecursiveIn {o} f) :
    ∃ e, run o e = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg =>
      obtain rfl : g = o := Set.mem_singleton_iff.mp hg
      exact ⟨.query, rfl⟩
  | pair _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨d, rfl⟩ := hg
      exact ⟨.pair e d, rfl⟩
  | comp _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨d, rfl⟩ := hg
      exact ⟨.comp e d, rfl⟩
  | prec _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨d, rfl⟩ := hg
      refine ⟨.prec e d, funext fun z => ?_⟩
      rcases hz : z.unpair with ⟨a, n⟩
      simp only [run, hz]
      clear hz z
      induction n with
      | zero => rfl
      | succ n ih => simp only [iterate, ih] <;> rfl
  | rfind _ hf =>
      obtain ⟨e, rfl⟩ := hf
      refine ⟨.search e, funext fun a => ?_⟩
      rfl

-- Each convergent computation depends on a finite initial segment of the oracle.
private def Local (o : ℕ →. ℕ) (P : (ℕ →. ℕ) → Prop) : Prop :=
  ∃ k : ℕ, ∀ o', (∀ i < k, o' i = o i) → P o'

private theorem Local.pure {P : (ℕ →. ℕ) → Prop} (h : ∀ o, P o) (o : ℕ →. ℕ) :
    Local o P := ⟨0, fun o' _ => h o'⟩

private theorem Local.and {o : ℕ →. ℕ} {P Q : (ℕ →. ℕ) → Prop}
    (hP : Local o P) (hQ : Local o Q) : Local o fun o' => P o' ∧ Q o' := by
  obtain ⟨k, hk⟩ := hP
  obtain ⟨l, hl⟩ := hQ
  exact ⟨max k l, fun o' h => ⟨hk o' fun i hi => h i (lt_of_lt_of_le hi (le_max_left ..)),
    hl o' fun i hi => h i (lt_of_lt_of_le hi (le_max_right ..))⟩⟩

private theorem Local.imp {o : ℕ →. ℕ} {P Q : (ℕ →. ℕ) → Prop}
    (hP : Local o P) (h : ∀ o', P o' → Q o') : Local o Q :=
  let ⟨k, hk⟩ := hP
  ⟨k, fun o' hg => h o' (hk o' hg)⟩

private theorem local_bounded {o : ℕ →. ℕ} {P : ℕ → (ℕ →. ℕ) → Prop}
    (n : ℕ) (h : ∀ i < n, Local o (P i)) : Local o fun o' => ∀ i < n, P i o' := by
  induction n with
  | zero => exact Local.pure (fun _ i hi => (Nat.not_lt_zero i hi).elim) _
  | succ n ih =>
      apply ((ih fun i hi => h i (Nat.lt_succ_of_lt hi)).and (h n (Nat.lt_succ_self n))).imp
      rintro o' ⟨h₁, h₂⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h₁ i hlt
      · exact h₂

private theorem run_local (o : ℕ →. ℕ) (e : Program) {n a : ℕ} (h : a ∈ run o e n) :
    Local o fun o' => a ∈ run o' e n := by
  induction e generalizing n a with
  | zero | succ | left | right => exact Local.pure (fun _ => h) _
  | query => exact ⟨n + 1, fun o' ho => by simpa only [run, ho n (Nat.lt_succ_self n)] using h⟩
  | pair f g ihf ihg =>
      obtain ⟨b, hb, ha⟩ := Part.mem_bind_iff.mp h
      obtain ⟨c, hc, rfl⟩ := Part.mem_map_iff _ |>.mp ha
      exact ((ihf hb).and (ihg hc)).imp fun _ ⟨hb', hc'⟩ =>
        Part.mem_bind hb' (Part.mem_map _ hc')
  | comp f g ihf ihg =>
      obtain ⟨b, hb, ha⟩ := Part.mem_bind_iff.mp h
      exact ((ihg hb).and (ihf ha)).imp fun _ ⟨hb', ha'⟩ => Part.mem_bind hb' ha'
  | prec f g ihf ihg =>
      rcases hn : n.unpair with ⟨p, k⟩
      simp only [run, hn] at h ⊢
      clear hn n
      induction k generalizing a with
      | zero => exact ihf h
      | succ k ih =>
          obtain ⟨b, hb, ha⟩ := Part.mem_bind_iff.mp h
          exact ((ih hb).and (ihg ha)).imp fun _ ⟨hb', ha'⟩ => Part.mem_bind hb' ha'
  | search f ih =>
      simp only [run] at h ⊢
      have hm := Nat.mem_rfind.mp h
      have aux (i : ℕ) (b : Bool)
          (hb : b ∈ (run o f (Nat.pair n i)).map (fun m => decide (m = 0))) :
          Local o (fun o' => b ∈ (run o' f (Nat.pair n i)).map (fun m => decide (m = 0))) := by
        obtain ⟨m, hm, rfl⟩ := (Part.mem_map_iff _).mp hb
        exact (ih hm).imp fun _ hm' => Part.mem_map _ hm'
      exact ((aux a true hm.1).and (local_bounded a fun i hi => aux i false (hm.2 hi))).imp
        fun _ hh => Nat.mem_rfind.mpr hh


-- Composition and primitive recursion on encoded data with access to oracles.
section Computation

open Encodable

variable {O : Set (ℕ →. ℕ)} {α β γ : Type}
  [Primcodable α] [Primcodable β] [Primcodable γ]
  [Inhabited α] [Inhabited β] [Inhabited γ]

private def decodeD (α : Type) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (decode (α := α) n).getD default

private theorem primDecodeD : Primrec (decodeD α) := Primrec.option_getD_default.comp Primrec.decode

private theorem decodeD_encode (a : α) : decodeD α (encode a) = a := by simp [decodeD]

private def Comp (O : Set (ℕ →. ℕ)) (f : α → β) : Prop :=
  Nat.RecursiveIn O fun n => Part.some (encode (f (decodeD α n)))

private theorem cp {f : α → β} (hf : Primrec f) : Comp O f :=
  (Primrec.nat_iff.mp (Primrec.encode.comp (hf.comp primDecodeD))).recursiveIn

private theorem cc {f : β → γ} {g : α → β} (hf : Comp O f) (hg : Comp O g) :
    Comp O (fun a => f (g a)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by simp [decodeD_encode]

private theorem cpPair {f : α → β} {g : α → γ} (hf : Comp O f) (hg : Comp O g) :
    Comp O (fun a => (f a, g a)) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by
    change (Part.some (encode (f (decodeD α n)))).bind
      (fun a => (Part.some (encode (g (decodeD α n)))).map (Nat.pair a)) = _
    simp [Part.bind_some]

private theorem cp₂ {f : α → β → γ} {a : Type} [Primcodable a] [Inhabited a]
    {g : a → α} {h : a → β} (hf : Primrec₂ f) (hg : Comp O g) (hh : Comp O h) :
    Comp O (fun x => f (g x) (h x)) := cc (cp hf) (cpPair hg hh)

private theorem cOracle {f : ℕ → ℕ} (hf : (fun i => Part.some (f i)) ∈ O) :
    Comp O f := by
  simpa [Comp, decodeD] using (Nat.RecursiveIn.oracle _ hf)

private theorem cNat {f : ℕ → ℕ} (hf : Comp O f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) := by simpa [Comp, decodeD] using hf

private theorem cRec {base : α → β} {step : α × (ℕ × β) → β}
    (hb : Comp O base) (hs : Comp O step) :
    Comp O (fun p : α × ℕ => Nat.rec (motive := fun _ => β) (base p.1) (fun j v => step (p.1, j, v)) p.2) := by
  have hn : Nat.Primrec (fun n => encode (decodeD (α × ℕ) n)) :=
    Primrec.nat_iff.mp (Primrec.encode.comp primDecodeD)
  apply (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec hb hs) hn.recursiveIn).of_eq
  intro n
  change (Part.some (encode (decodeD (α × ℕ) n)) >>= _) =
    Part.some (encode (Nat.rec (motive := fun _ => β) (base (decodeD (α × ℕ) n).1)
      (fun j v => step ((decodeD (α × ℕ) n).1, j, v)) (decodeD (α × ℕ) n).2))
  generalize decodeD (α × ℕ) n = p
  rcases p with ⟨a, k⟩
  simp only [Part.bind_eq_bind, Part.bind_some, encode_prod_val, encode_nat, Nat.unpair_pair]
  induction k with
  | zero => simp [decodeD_encode]
  | succ k ih =>
      simp only [Nat.rec_add_one, ih, Part.bind_some]
      have he (v : β) : decodeD (α × ℕ × β) (Nat.pair (encode a) (Nat.pair k (encode v))) =
          (a, k, v) := by
        simpa only [encode_prod_val, encode_nat] using decodeD_encode (a, k, v)
      rw [he]

end Computation


open Encodable

private theorem initial_length (x : RealBits) (n : ℕ) : (initial x n).length = n := by
  simp [initial]

private theorem initial_succ (x : RealBits) (n : ℕ) :
    initial x (n + 1) = initial x n ++ [x n] := by simp [initial, List.range_succ]

private theorem initial_take (x : RealBits) {m n : ℕ} (h : m ≤ n) :
    (initial x n).take m = initial x m := by
  rw [initial, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rfl

private theorem initial_prefix (x : RealBits) {m n : ℕ} (h : m ≤ n) :
    initial x m <+: initial x n :=
  (initial_take x h) ▸ List.take_prefix _ _

private theorem initial_get (x : RealBits) {n i : ℕ} (h : i < n) :
    (initial x n)[i]? = some (x i) := by simp [initial, h]

private theorem prefix_get {s t : Node} (h : s <+: t) {i : ℕ} (hi : i < s.length) :
    t[i]? = s[i]? :=
  ((List.prefix_iff_getElem?).mp h i hi).trans
    (List.getElem?_eq_getElem hi).symm

private theorem prefix_or_prefix {s t u : Node} (hs : s <+: u) (ht : t <+: u) :
    s <+: t ∨ t <+: s := by
  rw [List.prefix_iff_eq_take.mp hs, List.prefix_iff_eq_take.mp ht]
  rcases le_total s.length t.length with h | h
  · exact Or.inl (List.take_isPrefix_take.mpr (Or.inl h))
  · exact Or.inr (List.take_isPrefix_take.mpr (Or.inl h))

private theorem prefix_same_length {s t : Node} (h : s <+: t) (hl : s.length = t.length) : s = t := by
  rw [List.prefix_iff_eq_take.mp h, hl, List.take_length]

private theorem prefix_more {s t : Node} (h : s <+: t) (hl : s.length < t.length) :
    ∃ b, s ++ [b] <+: t := by
  exact ⟨t[s.length], List.concat_get_prefix h hl⟩

private theorem chain_branch (s : ℕ → Node) (hs : ∀ n, s n <+: s (n + 1))
    (hl : ∀ n, n ≤ (s n).length) :
    ∃ x : RealBits, ∀ n, s n <+: initial x (s n).length := by
  have hm : ∀ {i j : ℕ}, i ≤ j → s i <+: s j := by
    intro i j hij
    induction hij with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hs _)
  let x : RealBits := fun i => ((s (i + 1))[i]?).getD false
  refine ⟨x, fun n => List.prefix_iff_getElem?.2 ?_⟩
  intro i hi
  rw [initial_get _ hi]
  congr 1
  dsimp [x]
  have h' : i < (s (i + 1)).length := (Nat.lt_succ_self i).trans_le (hl (i + 1))
  rcases le_total n (i + 1) with h | h
  · rw [prefix_get (hm h) hi, List.getElem?_eq_getElem hi]; rfl
  · rw [← prefix_get (hm h) h', List.getElem?_eq_getElem hi]; rfl

private theorem branch_exists {T : Set Node} (hT : OMA.S_mo_184346.Perfect T) : ∃ x, Branch T x := by
  classical
  have hn (s : {s : Node // s ∈ T}) :
      ∃ t : {s : Node // s ∈ T}, s.val <+: t.val ∧ s.val.length < t.val.length := by
    obtain ⟨t, hp, h₀, _⟩ := hT.split s.property
    exact ⟨⟨t ++ [false], h₀⟩, hp.trans (List.prefix_append ..),
      hp.length_le.trans_lt (by simp)⟩
  choose next hnext using hn
  let s := fun n => next^[n] (⟨[], hT.root⟩ : {s : Node // s ∈ T})
  have hs (n : ℕ) : s (n + 1) = next (s n) := Function.iterate_succ_apply' ..
  have hl : ∀ n, n ≤ (s n).val.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [hs]; exact Nat.succ_le_of_lt (ih.trans_lt (hnext _).2)
  obtain ⟨x, hx⟩ := chain_branch (fun n => (s n).val)
    (fun n => by simpa only [hs] using (hnext (s n)).1) hl
  refine ⟨x, fun n => hT.closed ?_ (s n).property⟩
  rw [prefix_same_length (hx n) (initial_length x _).symm]
  exact initial_prefix x (hl n)

private noncomputable def treeBit (T : Set Node) (s : Node) : Bool := by
  classical exact decide (s ∈ T)

private theorem treeBit_true {T : Set Node} {s : Node} : treeBit T s = true ↔ s ∈ T := by
  classical simp [treeBit]

private theorem cpBoolNat : Primrec Bool.toNat := by
  apply (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
  intro b
  cases b <;> rfl

private theorem cpNeZero : Primrec (fun n : ℕ => decide (n ≠ 0)) :=
  (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide

private theorem cTreeBit {O : Set (ℕ →. ℕ)} {T : Set Node} (h : treeOracle T ∈ O) :
    Comp O (treeBit T) := by
  classical
  let get : ℕ → ℕ := fun n => if ∃ s ∈ T, encode s = n then 1 else 0
  have hg : Comp O get := cOracle h
  have hc := cc (cp cpNeZero) (cc hg (cp (Primrec.encode : Primrec (encode : Node → ℕ))))
  refine (show Nat.RecursiveIn O _ from hc).of_eq fun n => ?_
  have he (s : Node) : (∃ u ∈ T, encode u = encode s) ↔ s ∈ T :=
    ⟨fun ⟨u, hu, he⟩ => encode_injective he ▸ hu, fun hs => ⟨s, hs, rfl⟩⟩
  congr 2
  dsimp [get, treeBit]
  by_cases hmem : decodeD Node n ∈ T <;> simp [he, hmem]

private theorem fromTreeBit {O : Set (ℕ →. ℕ)} {T : Set Node} (h : Comp O (treeBit T)) :
    Nat.RecursiveIn O (treeOracle T) := by
  classical
  let g : ℕ → Option Node := decode₂ Node
  have hg : Primrec g := Primrec.decode₂
  have hInput : Comp O fun n => (g n).getD [] :=
    cp (Primrec.option_getD.comp hg (Primrec.const []))
  have hRead : Comp O fun n => (treeBit T ((g n).getD [])).toNat :=
    cc (cp cpBoolNat) (cc h hInput)
  have hOutput : Comp O fun n => if (g n).isSome then (treeBit T ((g n).getD [])).toNat else 0 := by
    have hc : Comp O (fun p : Bool × ℕ => bif p.1 then p.2 else 0) :=
      cp (Primrec.cond Primrec.fst Primrec.snd (Primrec.const 0))
    have he := cc hc (cpPair (cp (Primrec.option_isSome.comp hg)) hRead)
    exact (show Nat.RecursiveIn O _ from he).of_eq fun n => by
      simp [Bool.cond_eq_ite]
  apply (cNat hOutput).of_eq
  intro n
  change Part.some (if (g n).isSome then (treeBit T ((g n).getD [])).toNat else 0) = _
  cases hn : g n with
  | none =>
      have he : ¬ ∃ s ∈ T, encode s = n := by
        rintro ⟨s, _, hsn⟩
        have := (decode₂_eq_some.mpr hsn : g n = some s)
        have hNone : (none : Option Node) = some s := hn.symm.trans this
        contradiction
      simp [hn, treeOracle, he]
  | some s =>
      have he : (∃ u ∈ T, encode u = n) ↔ s ∈ T := by
        have e : encode s = n := decode₂_eq_some.mp hn
        constructor
        · rintro ⟨u, hu, hu'⟩
          exact encode_injective (hu'.trans e.symm) ▸ hu
        · exact fun hs => ⟨s, hs, e⟩
      simp only [hn, Option.isSome_some, ite_true, Option.getD_some, treeOracle, he, treeBit]
      split <;> simp_all

private theorem cRealBit {O : Set (ℕ →. ℕ)} {x : RealBits} (h : bitOracle x ∈ O) :
    Comp O x := by
  have hc := cc (cp cpNeZero) (cOracle h)
  apply (show Nat.RecursiveIn O _ from hc).of_eq
  intro n
  change Part.some (encode (decide ((x n).toNat ≠ 0))) = Part.some (encode (x n))
  cases x n <;> rfl

private theorem cpPrefix : Primrec₂ (fun s t : Node => decide (s <+: t)) := by
  refine (Primrec.eq.comp Primrec.fst (Primrec.list_take.comp
    (Primrec.list_length.comp Primrec.fst) Primrec.snd)).decide.of_eq ?_
  intro p
  simp [List.prefix_iff_eq_take]

private noncomputable def restrictTree (T : Set Node) (s : Node) : Set Node :=
  {t ∈ T | t <+: s ∨ s <+: t}

private theorem restrictOracle (T : Set Node) (s : Node) :
    TuringReducible (treeOracle (restrictTree T s)) (treeOracle T) := by
  apply RecursiveIn.iff_nat.mpr
  apply fromTreeBit
  have h := cpPair (O := {treeOracle T}) (cp₂ cpPrefix (cp Primrec.id) (cp (Primrec.const s)))
    (cp₂ cpPrefix (cp (Primrec.const s)) (cp Primrec.id))
  have hOr : Primrec (fun p : Bool × Bool => p.1 || p.2) :=
    Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd
  have hAnd : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
    (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
      (fun ⟨a, b⟩ => by cases a <;> rfl)
  have h' := cc (cp hAnd) (cpPair (cTreeBit (Set.mem_singleton _)) (cc (cp hOr) h))
  apply (show Nat.RecursiveIn _ _ from h').of_eq
  intro n
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [treeBit_true, restrictTree]
  tauto

private noncomputable def restrict (p : Condition) (s : Node) (hs : s ∈ p.tree) : Condition where
  tree := restrictTree p.tree s
  perfect := by
    refine ⟨⟨p.perfect.root, Or.inl (List.nil_prefix)⟩, ?_, ?_⟩
    · rintro a b hab ⟨hb, hbs | hsb⟩
      · exact ⟨p.perfect.closed hab hb, Or.inl (hab.trans hbs)⟩
      · exact ⟨p.perfect.closed hab hb, prefix_or_prefix hab hsb⟩
    · rintro t ⟨ht, hts | hst⟩
      · obtain ⟨u, hsu, h₀, h₁⟩ := p.perfect.split hs
        exact ⟨u, hts.trans hsu, ⟨h₀, Or.inr (hsu.trans (List.prefix_append ..))⟩,
          ⟨h₁, Or.inr (hsu.trans (List.prefix_append ..))⟩⟩
      · obtain ⟨u, htu, h₀, h₁⟩ := p.perfect.split ht
        exact ⟨u, htu, ⟨h₀, Or.inr ((hst.trans htu).trans (List.prefix_append ..))⟩,
          ⟨h₁, Or.inr ((hst.trans htu).trans (List.prefix_append ..))⟩⟩
  pointed := fun x hx => (restrictOracle p.tree s).trans (p.pointed x fun n => (hx n).1)

private theorem restrict_le (p : Condition) {s : Node} (hs : s ∈ p.tree) : restrict p s hs ≤ p :=
  fun _ ht => ht.1

private theorem restrict_branch (p : Condition) {s : Node} {hs : s ∈ p.tree} {x : RealBits}
    (hx : Branch (restrict p s hs).tree x) : initial x s.length = s := by
  rcases (hx s.length).2 with h | h
  · exact prefix_same_length h (initial_length x s.length)
  · exact (prefix_same_length h (initial_length x s.length).symm).symm


private noncomputable def splits (T : Set Node) (s : Node) : Bool :=
  treeBit T (s ++ [false]) && treeBit T (s ++ [true])

private theorem splits_true {T : Set Node} {s : Node} :
    splits T s = true ↔ s ++ [false] ∈ T ∧ s ++ [true] ∈ T := by
  simp [splits, Bool.and_eq_true, treeBit_true]

private theorem cSplits {O : Set (ℕ →. ℕ)} {T : Set Node} (h : treeOracle T ∈ O) :
    Comp O (splits T) := by
  have h₀ := cc (cTreeBit h) (cp (Primrec.list_concat.comp Primrec.id (Primrec.const false)))
  have h₁ := cc (cTreeBit h) (cp (Primrec.list_concat.comp Primrec.id (Primrec.const true)))
  have hAnd : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
    (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
      (fun ⟨a, b⟩ => by cases a <;> rfl)
  exact cc (f := fun p : Bool × Bool => p.1 && p.2) (cp hAnd) (cpPair h₀ h₁)

-- Record each choice at a splitting node along the given finite string.
private noncomputable def traceAux (T : Set Node) (s : Node) : ℕ → Node
  | 0 => []
  | n + 1 => if splits T (s.take n) then traceAux T s n ++ [s.getD n false] else traceAux T s n

private noncomputable def trace (T : Set Node) (s : Node) : Node :=
  traceAux T s s.length

private theorem cTrace {O : Set (ℕ →. ℕ)} {T : Set Node} (h : treeOracle T ∈ O) :
    Comp O (trace T) := by
  let step := fun p : Node × ℕ × Node =>
    if splits T (p.1.take p.2.1) then p.2.2 ++ [p.1.getD p.2.1 false] else p.2.2
  have hc : Comp O step := by
    have hi := cp (O := O) (Primrec.fst.comp Primrec.snd : Primrec (fun p : Node × ℕ × Node => p.2.1))
    have hs := cp (O := O) (Primrec.fst : Primrec (fun p : Node × ℕ × Node => p.1))
    have hv := cp (O := O) (Primrec.snd.comp Primrec.snd : Primrec (fun p : Node × ℕ × Node => p.2.2))
    have hsplit := cc (cSplits h) (cp₂ Primrec.list_take hi hs)
    have happ := cp₂ (f := fun (s : Node) (b : Bool) => s ++ [b]) Primrec.list_concat hv
      (cp₂ (f := fun (s : Node) (i : ℕ) => s.getD i false) (Primrec.list_getD false) hs hi)
    have hr := cc (cp (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))) (cpPair hsplit (cpPair happ hv))
    apply (show Nat.RecursiveIn O _ from hr).of_eq
    intro n
    simp [step, Bool.cond_eq_ite]
  apply (show Nat.RecursiveIn O _ from cc (cRec (cp (Primrec.const ([] : Node))) hc)
    (cpPair (cp Primrec.id) (cp Primrec.list_length))).of_eq
  intro n
  congr 2
  let s := decodeD Node n
  change Nat.rec [] (fun j v => step (s, j, v)) s.length = traceAux T s s.length
  generalize s.length = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [traceAux, step, ih]

private theorem traceAux_prefix (T : Set Node) (s : Node) {n m : ℕ} (h : n ≤ m) :
    traceAux T s n <+: traceAux T s m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih =>
      apply ih.trans
      simp only [traceAux]
      split
      · exact List.prefix_append ..
      · exact List.prefix_rfl

private theorem traceAux_agree (T : Set Node) {s t : Node} (h : s <+: t)
    {n : ℕ} (hn : n ≤ s.length) : traceAux T s n = traceAux T t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hp : s.take n = t.take n := by
        conv_lhs => rw [List.prefix_iff_eq_take.mp h]
        simp [List.take_take, Nat.min_eq_left (by omega : n ≤ s.length)]
      have hg : t[n]? = s[n]? := prefix_get h (by omega)
      simp only [traceAux, hp, ih (by omega : n ≤ s.length), List.getD, hg]

private theorem trace_prefix (T : Set Node) {s t : Node} (h : s <+: t) :
    trace T s <+: trace T t := by
  unfold trace
  rw [traceAux_agree T h le_rfl]
  exact traceAux_prefix T t h.length_le

private theorem trace_child (T : Set Node) (s : Node) (b : Bool) :
    trace T (s ++ [b]) = if splits T s then trace T s ++ [b] else trace T s := by
  unfold trace
  rw [show (s ++ [b]).length = s.length + 1 by simp, traceAux,
    ← traceAux_agree T (List.prefix_append s [b]) le_rfl]
  simp [List.getD]

private theorem trace_no_splits (T : Set Node) {s t : Node} (h : s <+: t)
    (hNo : ∀ i, s.length ≤ i → i < t.length → splits T (t.take i) = false) :
    trace T t = trace T s := by
  have hAux (n : ℕ) (hn : s.length ≤ n) (hnt : n ≤ t.length) :
      traceAux T t n = traceAux T t s.length := by
    induction n with
    | zero => rw [show s.length = 0 by omega]
    | succ n ih =>
        by_cases he : n + 1 = s.length
        · rw [he]
        · rw [traceAux, hNo n (by omega) (by omega)]
          exact ih (by omega) (by omega)
  exact (hAux t.length h.length_le le_rfl).trans (traceAux_agree T h le_rfl).symm

private theorem first_split {T : Set Node} (hT : OMA.S_mo_184346.Perfect T) {s : Node} (hs : s ∈ T) :
    ∃ t, s <+: t ∧ splits T t = true ∧
      ∀ i, s.length ≤ i → i < t.length → splits T (t.take i) = false := by
  classical
  let P := fun n => ∃ t : Node, t.length = n ∧ s <+: t ∧ splits T t = true
  obtain ⟨u, hsu, hu⟩ := hT.split hs
  have hex : ∃ n, P n := ⟨u.length, u, rfl, hsu, splits_true.mpr hu⟩
  obtain ⟨t, hlen, ht, hsplit⟩ := Nat.find_spec hex
  refine ⟨t, ht, hsplit, fun i hsi hit => Bool.eq_false_iff.mpr ?_⟩
  intro hi
  have hpre : s <+: t.take i := by
    rw [List.prefix_iff_eq_take.mp ht]
    exact List.take_isPrefix_take.mpr (Or.inl hsi)
  exact Nat.find_min hex (hlen ▸ hit)
    ⟨t.take i, by simp [Nat.min_eq_left hit.le], hpre, hi⟩

private theorem branch_split {T : Set Node} (hT : OMA.S_mo_184346.Perfect T) {x : RealBits}
    (hx : Branch T x) (n : ℕ) : ∃ k ≥ n, splits T (initial x k) = true := by
  obtain ⟨t, ht, hsplit, hfirst⟩ := first_split hT (hx n)
  have hnt : n ≤ t.length := by simpa [initial_length] using ht.length_le
  have hmatch (i : ℕ) (hi : i ≤ t.length) : initial x i = t.take i := by
    induction i with
    | zero => simp [initial]
    | succ i ih =>
        by_cases hni : i < n
        · rw [← initial_take x (show i + 1 ≤ n by omega), List.prefix_iff_eq_take.mp ht,
            initial_length, List.take_take, Nat.min_eq_left (show i + 1 ≤ n by omega)]
        · have ht₀ := ih (by omega : i ≤ t.length)
          obtain ⟨b, hb⟩ := prefix_more (List.take_prefix i t)
            (by simp [Nat.min_eq_left (show i ≤ t.length by omega)]; omega)
          have hlen : ((t.take i) ++ [b]).length = i + 1 := by simp [Nat.min_eq_left (show i ≤ t.length by omega)]
          have hb' : (t.take i) ++ [b] = t.take (i + 1) :=
            hlen ▸ List.prefix_iff_eq_take.mp hb
          have hbit : x i = b := by
            by_contra hne
            have h₀ : (t.take i) ++ [b] ∈ T := hT.closed hb (hT.closed (List.prefix_append ..)
              (splits_true.mp hsplit).1)
            have h₁ : (t.take i) ++ [x i] ∈ T := by
              rw [← ht₀, ← initial_succ]; exact hx _
            have hbad : splits T (t.take i) = true := by
              apply splits_true.mpr
              cases b <;> cases x i <;> simp_all
            have he := hfirst i (by rw [initial_length]; omega) (by omega)
            rw [hbad] at he
            contradiction
          rw [initial_succ, ht₀, hbit, hb']
  exact ⟨t.length, hnt, by rw [hmatch t.length le_rfl, List.take_length]; exact hsplit⟩

private theorem trace_unbounded {T : Set Node} (hT : OMA.S_mo_184346.Perfect T) {x : RealBits}
    (hx : Branch T x) (k : ℕ) : ∃ n, k ≤ (trace T (initial x n)).length := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, hs⟩ := branch_split hT hx n
      have hle := (trace_prefix T (initial_prefix x hm)).length_le
      refine ⟨m + 1, ?_⟩
      simp only [initial_succ, trace_child, hs, ite_true, List.length_append, List.length_singleton]
      omega

private def TraceOK (x : RealBits) (t : Node) : Prop :=
  ∀ i < t.length, i % 2 = 0 → t.getD i false = x (i / 2)

private theorem traceOK_prefix {x : RealBits} {s t : Node} (h : s <+: t)
    (ht : TraceOK x t) : TraceOK x s := by
  intro i hi hEven
  have he := ht i (hi.trans_le h.length_le) hEven
  simpa only [List.getD, prefix_get h hi] using he

private theorem traceOK_child {x : RealBits} {s : Node} {b : Bool} (h : TraceOK x s)
    (hb : s.length % 2 = 0 → b = x (s.length / 2)) :
    TraceOK x (s ++ [b]) := by
  intro i hi hEven
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh | rfl
  · simpa only [List.getD, prefix_get (List.prefix_append s [b]) hh] using h i hh hEven
  · simpa [List.getD, List.getElem?_append_right] using hb hEven

-- Fix the even-numbered choices to the target real and leave the odd-numbered choices free.
private noncomputable def codedTree (T : Set Node) (x : RealBits) : Set Node :=
  {s ∈ T | TraceOK x (trace T s)}

private theorem codedPerfect {T : Set Node} (hT : OMA.S_mo_184346.Perfect T) (x : RealBits) :
    OMA.S_mo_184346.Perfect (codedTree T x) := by
  refine ⟨⟨hT.root, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp [trace, traceAux] at hi
  · rintro s t hst ⟨ht, hOK⟩
    exact ⟨hT.closed hst ht, traceOK_prefix (trace_prefix T hst) hOK⟩
  · have splitHere (s : Node) (hs : s ∈ codedTree T x) :
        ∃ t, s <+: t ∧ splits T t = true ∧ trace T t = trace T s ∧ t ∈ codedTree T x := by
      obtain ⟨t, hst, hsplit, hNo⟩ := first_split hT hs.1
      have he := trace_no_splits T hst hNo
      exact ⟨t, hst, hsplit, he, hT.closed (List.prefix_append ..) (splits_true.mp hsplit).1,
        he.symm ▸ hs.2⟩
    have child (t : Node) (ht : t ∈ codedTree T x) (hS : splits T t = true) (b : Bool)
        (hb : (trace T t).length % 2 = 0 → b = x ((trace T t).length / 2)) :
        t ++ [b] ∈ codedTree T x := by
      refine ⟨?_, ?_⟩
      · cases b
        · exact (splits_true.mp hS).1
        · exact (splits_true.mp hS).2
      · simpa only [trace_child, hS, if_true] using traceOK_child ht.2 hb
    intro s hs
    obtain ⟨t, hst, hsplit, _, ht⟩ := splitHere s hs
    by_cases he : (trace T t).length % 2 = 0
    · let b := x ((trace T t).length / 2)
      obtain ⟨u, htu, huS, huEq, hu⟩ := splitHere (t ++ [b]) (child t ht hsplit b fun _ => rfl)
      have hodd : (trace T u).length % 2 ≠ 0 := by
        simp only [huEq, trace_child, hsplit, ite_true, List.length_append, List.length_singleton]
        omega
      exact ⟨u, hst.trans ((List.prefix_append t [b]).trans htu), child u hu huS false
        (fun h => (hodd h).elim), child u hu huS true (fun h => (hodd h).elim)⟩
    · exact ⟨t, hst, child t ht hsplit false (fun h => (he h).elim),
        child t ht hsplit true (fun h => (he h).elim)⟩

private def checkAux (x : RealBits) (t : Node) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    checkAux x t i && (if i % 2 = 0 then t.getD i false == x (i / 2) else true)

private theorem checkAux_ok (x : RealBits) (t : Node) (n : ℕ) :
    checkAux x t n = true ↔ ∀ i < n, i % 2 = 0 → t.getD i false = x (i / 2) := by
  induction n with
  | zero => simp [checkAux]
  | succ n ih =>
      rw [checkAux, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h, hn⟩ i hi he
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact h i hlt he
        · simpa [he] using hn
      · intro h
        refine ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), ?_⟩
        by_cases he : n % 2 = 0
        · simpa [he] using h n (Nat.lt_succ_self n) he
        · simp [he]

private theorem cCheck {O : Set (ℕ →. ℕ)} {x : RealBits} (hx : bitOracle x ∈ O) :
    Comp O (fun t => checkAux x t t.length) := by
  let step := fun p : Node × ℕ × Bool =>
    p.2.2 && (if p.2.1 % 2 = 0 then p.1.getD p.2.1 false == x (p.2.1 / 2) else true)
  have hc : Comp O step := by
    have hi := cp (O := O) (Primrec.fst.comp Primrec.snd :
      Primrec (fun p : Node × ℕ × Bool => p.2.1))
    have ht := cp (O := O) (Primrec.fst : Primrec (fun p : Node × ℕ × Bool => p.1))
    have hv := cp (O := O) (Primrec.snd.comp Primrec.snd :
      Primrec (fun p : Node × ℕ × Bool => p.2.2))
    have hEven := cp₂ Primrec.beq (cp₂ Primrec.nat_mod hi (cp (Primrec.const 2)))
      (cp (Primrec.const 0))
    have hVal := cp₂ Primrec.beq (cp₂ (Primrec.list_getD false) ht hi)
      (cc (cRealBit hx) (cp₂ Primrec.nat_div hi (cp (Primrec.const 2))))
    have hClause := cc (cp (Primrec.cond Primrec.fst Primrec.snd (Primrec.const true)))
      (cpPair hEven hVal)
    have h := cc (cp (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false))) (cpPair hv hClause)
    apply (show Nat.RecursiveIn O _ from h).of_eq
    intro n
    congr 2
    dsimp [step]
    simp [Bool.cond_eq_ite]
  apply (show Nat.RecursiveIn O _ from cc (cRec (cp (Primrec.const true)) hc)
    (cpPair (cp Primrec.id) (cp Primrec.list_length))).of_eq
  intro n
  congr 2
  let t := decodeD Node n
  change Nat.rec true (fun j v => step (t, j, v)) t.length = checkAux x t t.length
  generalize t.length = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [checkAux, step, ih]

private theorem codedRecursive {O : Set (ℕ →. ℕ)} {T : Set Node} {x : RealBits}
    (hT : treeOracle T ∈ O) (hx : bitOracle x ∈ O) :
    Nat.RecursiveIn O (treeOracle (codedTree T x)) := by
  apply fromTreeBit
  have h := cc (cp (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)))
    (cpPair (cTreeBit hT) (cc (cCheck hx) (cTrace hT)))
  apply (show Nat.RecursiveIn O _ from h).of_eq
  intro n
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [Bool.cond_eq_ite, treeBit_true, codedTree, checkAux_ok, TraceOK]

private theorem cInitial {O : Set (ℕ →. ℕ)} {x : RealBits} (hx : bitOracle x ∈ O) :
    Comp O (initial x) := by
  have hStep : Comp O (fun p : Unit × ℕ × Node => p.2.2 ++ [x p.2.1]) :=
    cp₂ (f := fun (s : Node) (b : Bool) => s ++ [b]) Primrec.list_concat (cp (Primrec.snd.comp Primrec.snd))
      (cc (cRealBit hx) (cp (Primrec.fst.comp Primrec.snd)))
  have h := cc (cRec (cp (Primrec.const ([] : Node))) hStep)
    (cpPair (cp (Primrec.const ())) (cp (Primrec.id : Primrec (@id ℕ))))
  apply (show Nat.RecursiveIn O _ from h).of_eq
  intro n
  congr 2
  let j := decodeD ℕ n
  change Nat.rec [] (fun i t => t ++ [x i]) j = initial x j
  generalize j = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [initial_succ, ih]

private theorem cUnpair {O : Set (ℕ →. ℕ)} {f : ℕ × ℕ → ℕ}
    (h : Comp O f) : Nat.RecursiveIn O fun n => Part.some (f n.unpair) := by
  simpa only [Comp, decodeD, decode_prod_val, decode_nat, Option.bind_some, Option.map_some,
    Option.getD_some, encode_nat] using h

private theorem readCode {O : Set (ℕ →. ℕ)} {T : Set Node} {x y : RealBits}
    (hT : OMA.S_mo_184346.Perfect T) (ht : treeOracle T ∈ O) (hy : bitOracle y ∈ O)
    (hb : Branch (codedTree T x) y) : Nat.RecursiveIn O (bitOracle x) := by
  let w := fun p : ℕ × ℕ => trace T (initial y p.2)
  let f := fun p : ℕ × ℕ => if 2 * p.1 < (w p).length then 0 else 1
  let g := fun p : ℕ × ℕ => ((w p).getD (2 * p.1) false).toNat
  have hw : Comp O w := cc (cTrace ht) (cc (cInitial hy) (cp Primrec.snd))
  have hi : Comp O (fun p : ℕ × ℕ => 2 * p.1) :=
    cp₂ Primrec.nat_mul (cp (Primrec.const 2)) (cp Primrec.fst)
  have hlen := cc (cp Primrec.list_length) hw
  have hf : Comp O f := by
    have hlt := cp₂ Primrec.nat_lt.decide hi hlen
    have h := cc (cp (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1))) hlt
    apply (show Nat.RecursiveIn O _ from h).of_eq
    intro n
    simp [f, Bool.cond_eq_ite]
  have hg : Comp O g := cc (cp cpBoolNat) (cp₂ (f := fun (t : Node) (n : ℕ) => t.getD n false) (Primrec.list_getD false) hw hi)
  have hrs := Nat.RecursiveIn.rfind (cUnpair hf)
  have hpair := Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := O)) hrs
  apply (Nat.RecursiveIn.comp (cUnpair hg) hpair).of_eq_tot (g := fun k => (x k).toNat)
  intro k
  obtain ⟨n, hn⟩ := trace_unbounded hT (fun j => (hb j).1) (2 * k + 1)
  have hSearch (j : ℕ) : (f (k, j) = 0) ↔ 2 * k < (w (k, j)).length := by
    dsimp [f]
    split <;> simp_all
  obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun j => decide (f (k, j) = 0))
    (m := n) (by exact decide_eq_true (hSearch n |>.mpr hn))
  have hj' : j ∈ Nat.rfind (fun j => (fun m : ℕ => decide (m = 0)) <$>
      Part.some (f (Nat.pair k j).unpair)) := by
    simp only [Nat.unpair_pair]
    exact hj
  have hlt := (hSearch j).mp (by simpa using Nat.rfind_spec hj)
  have hx := (hb j).2 (2 * k) hlt (by omega)
  have hbit : g (k, j) = (x k).toNat := by
    have he : 2 * k / 2 = k := by omega
    rw [he] at hx
    exact congrArg Bool.toNat hx
  apply Part.mem_bind (a := Nat.pair k j)
  · rw [seq_eq_bind_map]
    apply Part.mem_bind (a := Nat.pair k)
    · exact Part.mem_map Nat.pair (Part.mem_some k)
    · exact Part.mem_map (Nat.pair k) hj'
  · simpa [Nat.unpair_pair, hbit] using Part.mem_some ((x k).toNat)

private noncomputable def codeBelow (p : Condition) (x : RealBits) : Condition where
  tree := codedTree p.tree x
  perfect := codedPerfect p.perfect x
  pointed := by
    intro y hy
    have hp : Nat.RecursiveIn {bitOracle y} (treeOracle p.tree) :=
      RecursiveIn.iff_nat.mp (p.pointed y fun n => (hy n).1)
    have hx : Nat.RecursiveIn {bitOracle y} (bitOracle x) :=
      (readCode p.perfect (O := {treeOracle p.tree, bitOracle y}) (by simp) (by simp) hy).subst
        (fun f hf => by
          rcases (show f = treeOracle p.tree ∨ f = bitOracle y by simpa using hf) with rfl | rfl
          · exact hp
          · exact .oracle _ (by simp))
    apply RecursiveIn.iff_nat.mpr
    exact (codedRecursive (O := {treeOracle p.tree, bitOracle x}) (by simp) (by simp)).subst
      (fun f hf => by
        rcases (show f = treeOracle p.tree ∨ f = bitOracle x by simpa using hf) with rfl | rfl
        · exact hp
        · exact hx)

private theorem codeBelow_le (p : Condition) (x : RealBits) : codeBelow p x ≤ p :=
  fun _ hs => hs.1

private theorem codeBelow_reads (p : Condition) (x y : RealBits)
    (hy : Branch (codeBelow p x).tree y) : TuringReducible (bitOracle x) (bitOracle y) := by
  apply RecursiveIn.iff_nat.mpr
  exact (readCode p.perfect (O := {treeOracle p.tree, bitOracle y}) (by simp) (by simp) hy).subst
    (fun f hf => by
      rcases (show f = treeOracle p.tree ∨ f = bitOracle y by simpa using hf) with rfl | rfl
      · exact RecursiveIn.iff_nat.mp (p.pointed y fun n => (hy n).1)
      · exact .oracle _ (by simp))

private theorem leRefl (p : Condition) : p ≤ p := fun _ h => h

private theorem leTrans {p q r : Condition} (hp : p ≤ q) (hq : q ≤ r) : p ≤ r :=
  fun _ h => hq (hp h)

private def Agrees (e : Program) (x : RealBits) (k : ℕ) (p : Condition) : Prop :=
  ∀ y, Branch p.tree y → (x k).toNat ∈ run (bitOracle y) e k

private def DenseReads (e : Program) (x : RealBits) (p : Condition) : Prop :=
  ∀ k q, q ≤ p → ∃ r, r ≤ q ∧ Agrees e x k r

private theorem stable_on_restriction {e : Program} {x y : RealBits} {k : ℕ} {p : Condition}
    (hy : Branch p.tree y) (h : (x k).toNat ∈ run (bitOracle y) e k) :
    ∃ q, q ≤ p ∧ Agrees e x k q := by
  obtain ⟨l, hl⟩ := run_local _ _ h
  refine ⟨restrict p (initial y l) (hy l), restrict_le p (hy l), ?_⟩
  intro z hz
  have he : initial z l = initial y l := by
    simpa only [initial_length] using restrict_branch p hz
  apply hl (bitOracle z)
  intro i hi
  have hzi := initial_get z hi
  have hyi := initial_get y hi
  rw [he, hyi] at hzi
  rw [bitOracle, bitOracle, Option.some.inj hzi]

-- If no program reads the target densely, avoid each program along a single branch.
private theorem dense_reads_below {p : Condition} {x : RealBits}
    (hp : ∀ y, Branch p.tree y → TuringReducible (bitOracle x) (bitOracle y)) :
    ∃ q, q ≤ p ∧ ∃ e, DenseReads e x q := by
  classical
  by_contra h
  have fail (q : {q : Condition // q ≤ p}) (e : Program) :
      ∃ (k : ℕ) (s : Condition), s ≤ q.val ∧ ∀ r, r ≤ s → ¬ Agrees e x k r := by
    have h' : ¬ DenseReads e x q.val := fun he => h ⟨q.val, q.property, e, he⟩
    unfold DenseReads at h'
    push Not at h'
    exact h'
  choose k avoid hAvoid hFail using fail
  obtain ⟨enumerate, hEnum⟩ := exists_surjective_nat Program
  let rejected := fun (q : {q : Condition // q ≤ p}) n => avoid q (enumerate n)
  let b := fun q n => Classical.choose (branch_exists (rejected q n).perfect)
  have hb (q : {q : Condition // q ≤ p}) (n : ℕ) : Branch (rejected q n).tree (b q n) :=
    Classical.choose_spec (branch_exists (rejected q n).perfect)
  let next := fun (q : {q : Condition // q ≤ p}) (n : ℕ) =>
    restrict (rejected q n) (initial (b q n) (n + 1)) (hb q n (n + 1))
  have hNext (q : {q : Condition // q ≤ p}) (n : ℕ) : next q n ≤ rejected q n :=
    restrict_le _ _
  let seq : ℕ → {q : Condition // q ≤ p} := Nat.rec ⟨p, leRefl p⟩
    (fun n q => ⟨next q n, leTrans (hNext q n) (leTrans (hAvoid q (enumerate n)) q.property)⟩)
  let s := fun n => rejected (seq n) n
  let node := fun n => initial (b (seq n) n) (n + 1)
  have hStep (n : ℕ) : (seq (n + 1)).val ≤ s n := hNext _ _
  have hS (n : ℕ) : s n ≤ (seq n).val := hAvoid _ _
  have hMono (n m : ℕ) (hnm : n ≤ m) : s m ≤ s n := by
    induction hnm with
    | refl => exact leRefl _
    | @step m' _ ih => exact leTrans (leTrans (hS (m' + 1)) (hStep m')) ih
  have hNode (n : ℕ) : node n ∈ (s n).tree := hb _ _ _
  have hPrefix (n : ℕ) : node n <+: node (n + 1) := by
    have hr : Branch (seq (n + 1)).val.tree (b (seq (n + 1)) (n + 1)) :=
      fun j => hS (n + 1) (hb (seq (n + 1)) (n + 1) j)
    have he := restrict_branch (s n) (hs := hNode n) hr
    have hn : (node n).length = n + 1 := initial_length ..
    rw [hn] at he
    simpa only [he] using initial_prefix (b (seq (n + 1)) (n + 1)) (Nat.le_succ (n + 1))
  obtain ⟨y, hY⟩ := chain_branch node hPrefix
    (fun n => by change n ≤ (initial _ (n + 1)).length; rw [initial_length]; exact Nat.le_succ n)
  have hy (n : ℕ) : Branch (s n).tree y := by
    intro j
    let m := max n j
    have hm : n ≤ m := le_max_left ..
    have hjm : j ≤ (node m).length := by
      change j ≤ (initial _ (m + 1)).length
      rw [initial_length]
      exact (le_max_right n j).trans (Nat.le_succ _)
    apply (s n).perfect.closed ?_ (hMono n m hm (hNode m))
    rw [prefix_same_length (hY m) (initial_length y _).symm]
    exact initial_prefix y hjm
  obtain ⟨e, he⟩ := run_complete (RecursiveIn.iff_nat.mp (hp y (fun j => (seq 0).property (hS 0 (hy 0 j)))))
  obtain ⟨n, rfl⟩ := hEnum e
  have hv : (x (k (seq n) (enumerate n))).toNat ∈ run (bitOracle y) (enumerate n)
      (k (seq n) (enumerate n)) := by
    rw [he]
    exact Part.mem_some _
  obtain ⟨r, hr, hA⟩ := stable_on_restriction (hy n) hv
  exact hFail (seq n) (enumerate n) r hr hA

private theorem dense_reads_unique {e : Program} {x y : RealBits} {p q r : Condition}
    (hx : DenseReads e x p) (hy : DenseReads e y q) (hp : r ≤ p) (hq : r ≤ q) : x = y := by
  funext k
  obtain ⟨s, hs, hxs⟩ := hx k r hp
  obtain ⟨t, ht, hyt⟩ := hy k s (leTrans hs hq)
  obtain ⟨w, hw⟩ := branch_exists t.perfect
  have h := Part.mem_unique (hxs w (fun n => ht (hw n))) (hyt w hw)
  cases hx' : x k <;> cases hy' : y k <;> simp_all

private theorem realEmbedding : Nonempty (OmegaOne ↪ RealBits) := by
  apply (Cardinal.lift_mk_le' (α := OmegaOne) (β := RealBits)).mp
  simpa [OmegaOne, RealBits, Cardinal.mk_ord_toType, Cardinal.mk_arrow,
    Cardinal.mk_bool] using Cardinal.aleph_one_le_continuum

-- The program index gives the input of the surjection in the extension.
private theorem collapse (p : Condition) : ∃ D, CollapseName p D := by
  obtain ⟨embed⟩ := realEmbedding
  obtain ⟨enum, hEnum⟩ := exists_surjective_nat Program
  let D := fun n a => {q : Condition | q ≤ p ∧ DenseReads (enum n) (embed a) q}
  refine ⟨D, fun _ _ _ h => h.1, ?_, ?_⟩
  · intro n a b q r s hq hr hs ht
    exact embed.injective (dense_reads_unique hq.2 hr.2 hs ht)
  · intro a q hq
    let x := embed a
    obtain ⟨r, hr, e, he⟩ := dense_reads_below (codeBelow_reads q x)
    obtain ⟨n, rfl⟩ := hEnum e
    have h' := leTrans hr (codeBelow_le q x)
    exact ⟨n, r, h', leTrans h' hq, he⟩

private noncomputable def full : Condition where
  tree := Set.univ
  perfect := ⟨Set.mem_univ _, fun {_ _} _ _ => Set.mem_univ _,
    fun {s} _ => ⟨s, List.prefix_rfl, Set.mem_univ _, Set.mem_univ _⟩⟩
  pointed := by
    intro x _
    apply RecursiveIn.iff_nat.mpr
    apply fromTreeBit
    have h : Comp {bitOracle x} (fun _ : Node => true) := cp (Primrec.const true)
    apply (show Nat.RecursiveIn _ _ from h).of_eq
    intro n
    simp [treeBit]

end OMA.P_mo_184346

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184346.main) := by
  intro h
  obtain ⟨D, hD⟩ := OMA.P_mo_184346.collapse OMA.P_mo_184346.full
  exact h OMA.P_mo_184346.full D hD
