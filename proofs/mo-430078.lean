import OMAStatements.S_mo_430078

open OMA.S_mo_430078 Part Encodable Nat.Partrec
namespace OMA

abbrev U (e x : ℕ) := (Code.ofNatCode e).eval x
lemma U_encode (c : Code) (x : ℕ) : U (encode c) x = c.eval x := by
  change (Denumerable.ofNat Code (encode c)).eval x = _
  rw [Denumerable.ofNat_encode]
lemma cpPair : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
lemma cpHalf : Computable (fun n : ℕ => n / 2) := (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
lemma cpEven : Computable (fun n : ℕ => decide (n % 2 = 0)) :=
  (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).to_comp
lemma cpEq {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun p => decide (f p = g p)) := (Primrec.beq (α := ℕ)).to_comp.comp hf hg
lemma cpIf {α β : Type} [Primcodable α] [Primcodable β] {r : α → Prop} [DecidablePred r]
    {f g : α → β} (hr : Computable (fun p => decide (r p))) (hf : Computable f) (hg : Computable g) :
    Computable (fun p => if r p then f p else g p) :=
  (Computable.cond hr hf hg).of_eq (fun p => by by_cases h : r p <;> simp [h])
lemma cpEval : Partrec₂ U := Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd

lemma bit_yes {A : Set ℕ} {x : ℕ} (h : x ∈ A) : membershipBit A x = 1 := by simp [membershipBit, h]
lemma bit_no {A : Set ℕ} {x : ℕ} (h : x ∉ A) : membershipBit A x = 0 := by simp [membershipBit, h]
@[simp] lemma bit_zero (A : Set ℕ) (x : ℕ) : membershipBit A x = 0 ↔ x ∉ A := by
  by_cases h : x ∈ A <;> simp [h, bit_yes, bit_no]
@[simp] lemma bit_one (A : Set ℕ) (x : ℕ) : membershipBit A x = 1 ↔ x ∈ A := by
  by_cases h : x ∈ A <;> simp [h, bit_yes, bit_no]
lemma bit_congr {A B : Set ℕ} {x y : ℕ} (h : x ∈ A ↔ y ∈ B) : membershipBit A x = membershipBit B y := by
  by_cases hx : x ∈ A
  · rw [bit_yes hx,bit_yes (h.mp hx)]
  · rw [bit_no hx,bit_no (hx ∘ h.mpr)]

noncomputable def bits (A : Set ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => bits A n ++ [membershipBit A n]
@[simp] lemma bits_len (A : Set ℕ) (n : ℕ) : (bits A n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih]
lemma bits_get (A : Set ℕ) (t x : ℕ) : (bits A t)[x]? = if x < t then Option.some (membershipBit A x) else none := by
  induction t with
  | zero => simp [bits]
  | succ t ih =>
    by_cases h : x < t
    · rw [bits, List.getElem?_append_left (by simpa only [bits_len] using h), ih, if_pos h, if_pos (by omega)]
    · rw [bits, List.getElem?_append_right (by simpa only [bits_len] using Nat.le_of_not_gt h), bits_len]
      by_cases h' : x = t
      · subst x; simp
      · have h1 : ¬ x < t + 1 := by omega
        have h2 : 1 ≤ x - t := by omega
        rw [if_neg h1, List.getElem?_eq_none (by simpa using h2)]
lemma bits_take (A : Set ℕ) {n t : ℕ} (h : n ≤ t) : (bits A t).take n = bits A n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, bits_get, bits_get]
  split <;> simp_all <;> omega
lemma cpBits {A : Set ℕ} (h : Computable (membershipBit A)) : Computable (bits A) := by
  apply (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × List ℕ) => p.2 ++ [membershipBit A p.1])
    Computable.id (Computable.const []) (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (h.comp (Computable.fst.comp Computable.snd)))).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => l ++ [membershipBit A n]) ih

def trial (p : ℕ) (l : List ℕ) : Option ℕ :=
  let a := Nat.unpair l.length
  let e := Nat.unpair p
  Code.evaln a.2 (Code.ofNatCode e.1) (Nat.pair (encode (l.take a.1)) e.2)
lemma cpTrial : Computable₂ trial := by
  have ha := Computable.unpair.comp (Computable.list_length.comp (Computable.snd : Computable (Prod.snd : ℕ × List ℕ → List ℕ)))
  have he := Computable.unpair.comp (Computable.fst : Computable (Prod.fst : ℕ × List ℕ → ℕ))
  exact Code.primrec_evaln.to_comp.comp
    (((Computable.snd.comp ha).pair ((Computable.ofNat Code).comp (Computable.fst.comp he))).pair
      (cpPair.comp (Computable.encode.comp (Primrec.list_take.to_comp.comp (Computable.fst.comp ha) Computable.snd)) (Computable.snd.comp he)))
def finishStep (p : ℕ) (l : List ℕ) : ℕ :=
    (trial p l).elim (2*Nat.pair l.length (Nat.pair p (encode l))+1) (2*·)
lemma cpFinish : Computable₂ finishStep := by
  have h := Primrec.nat_double_succ.to_comp.comp (cpPair.comp (Computable.list_length.comp (Computable.snd : Computable (Prod.snd : ℕ × List ℕ → List ℕ)))
    (cpPair.comp Computable.fst (Computable.encode.comp Computable.snd)))
  exact (Computable.option_casesOn cpTrial h (Primrec.nat_double.to_comp.comp Computable.snd).to₂).of_eq
    (fun ⟨p,l⟩ => by dsimp only [finishStep]; cases trial p l <;> rfl)
def engine (g : ℕ → ℕ) (s : ℕ) : ℕ :=
  if s % 2 = 0 then finishStep (g (s/2)) []
  else
    let p := Nat.unpair (s/2)
    let k := Nat.unpair p.1
    finishStep k.1 ((decode (α := List ℕ) k.2).getD [] ++ [p.2])
lemma cpEngine₂ {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) : Computable₂ (fun a s => engine (g a) s) := by
  have hh := cpHalf.comp (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ))
  have hp := Computable.unpair.comp hh
  have hk := Computable.unpair.comp (Computable.fst.comp hp)
  let d (p : ℕ × ℕ) : Option (List ℕ) := decode (Nat.unpair (Nat.unpair (p.2/2)).1).2
  have hd : Computable d := (Computable.decode (α := List ℕ)).comp (Computable.snd.comp hk)
  have hL := (Computable.option_casesOn hd (Computable.const []) Computable.snd.to₂).of_eq
    (g := fun p => (d p).getD []) (fun p => by cases d p <;> rfl)
  exact cpIf (cpEven.comp Computable.snd) (cpFinish.comp (hg.comp Computable.fst hh) (Computable.const []))
    (cpFinish.comp (Computable.fst.comp hk) (Computable.list_concat.comp hL (Computable.snd.comp hp)))
lemma cpEngine {g : ℕ → ℕ} (hg : Computable g) : Computable (engine g) :=
  (cpEngine₂ (g := fun _ s => g s) (hg.comp Computable.snd)).comp (Computable.const 0) Computable.id

noncomputable def move (e : ℕ) (A : Set ℕ) : ℕ →. ℕ ⊕ ℕ := fun s =>
  (U e s).map fun z => if z % 2 = 0 then Sum.inl (z / 2) else
    Sum.inr (2 * Nat.pair (Nat.unpair (z / 2)).2 (membershipBit A (Nat.unpair (z / 2)).1) + 1)
noncomputable def stepState (A : Set ℕ) (g : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 2*x
  | t+1 => 2 * Nat.pair (Nat.pair (g x) (encode (bits A t))) (membershipBit A t) + 1
lemma unhalf_odd (n : ℕ) : (2*n+1)/2 = n := by omega
lemma odd_mod (n : ℕ) : (2*n+1)%2 = 1 := by omega
lemma step_eq {e : ℕ} {g : ℕ → ℕ} (h : U e = fun s => Part.some (engine g s))
    (A : Set ℕ) (x t : ℕ) : move e A (stepState A g x t) = Part.some
      ((trial (g x) (bits A t)).elim (Sum.inr (stepState A g x (t+1))) Sum.inl) := by
  have h' : engine g (stepState A g x t) = finishStep (g x) (bits A t) := by
    cases t with
    | zero => simp [stepState, engine, bits]
    | succ t => simp [stepState, engine, odd_mod, unhalf_odd, bits]
  have he : U e (stepState A g x t) = Part.some (finishStep (g x) (bits A t)) :=
    (congrFun h _).trans (congrArg Part.some h')
  rw [move, he, finishStep]
  cases trial (g x) (bits A t) <;> simp [odd_mod, unhalf_odd, stepState]

lemma trial_spec (A : Set ℕ) (p y : ℕ) :
    (∃ t, trial p (bits A t) = Option.some y) ↔
    ∃ n, y ∈ U p.unpair.1 (Nat.pair (encode (bits A n)) p.unpair.2) := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t.unpair.1, Code.evaln_sound (k := t.unpair.2) ?_⟩
    simpa [trial, bits_take A (Nat.unpair_left_le t), Option.mem_def] using h
  · rintro ⟨n,h⟩
    obtain ⟨d,hd⟩ := Code.evaln_complete.mp h
    refine ⟨Nat.pair n d, ?_⟩
    simpa [trial, bits_take A (Nat.left_le_pair n d), Option.mem_def] using hd

lemma engine_sound {e : ℕ} {g : ℕ → ℕ} (h : U e = fun s => Part.some (engine g s))
    {A : Set ℕ} {x y : ℕ} (hy : y ∈ oracleEval e A x) :
    ∃ t, trial (g x) (bits A t) = Option.some y := by
  change y ∈ PFun.fix (move e A) (stepState A g x 0) at hy
  refine PFun.fixInduction' (C := fun s => ∀ t, s = stepState A g x t → ∃ t, trial (g x) (bits A t) = Option.some y) hy ?_ ?_ 0 rfl
  · intro s hs t ht
    subst s
    rw [step_eq h] at hs
    cases hh : trial (g x) (bits A t) with
    | none => simp [hh] at hs
    | some b =>
      simp [hh] at hs
      exact ⟨t, by simpa [hs] using hh⟩
  · intro s s' _ hh ih t ht
    subst s
    rw [step_eq h] at hh
    cases ht' : trial (g x) (bits A t) with
    | none => exact ih (t+1) (by simpa [ht'] using hh)
    | some b => simp [ht'] at hh

lemma engine_dom {e : ℕ} {g : ℕ → ℕ} (h : U e = fun s => Part.some (engine g s)) (A : Set ℕ) (x : ℕ) :
    (oracleEval e A x).Dom ↔ ∃ t y, trial (g x) (bits A t) = Option.some y := by
  constructor
  · intro hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t,ht⟩ := engine_sound h hy
    exact ⟨t,y,ht⟩
  · rintro ⟨t,y,hy⟩
    have ht (d s : ℕ) (hd : trial (g x) (bits A (s+d)) = Option.some y) :
        (PFun.fix (move e A) (stepState A g x s)).Dom := by
      induction d generalizing s with
      | zero =>
        exact (PFun.fix_stop (f := move e A) (b := y) (a := stepState A g x s) (by simp [step_eq h, show trial (g x) (bits A s) = Option.some y from hd])).fst
      | succ d ih =>
        cases he : trial (g x) (bits A s) with
        | none =>
          rw [PFun.fix_fwd_eq (f := move e A) (a := stepState A g x s) (a' := stepState A g x (s+1)) (by simp [step_eq h, he])]
          apply ih
          rwa [show s + 1 + d = s + (d+1) by omega]
        | some b =>
          exact (PFun.fix_stop (f := move e A) (b := b) (a := stepState A g x s) (by simp [step_eq h, he])).fst
    exact ht t 0 (by simpa using hy)

structure Near {β : Type} (F : ℕ → Part β) (f : Part β) : Prop where
  sound : ∀ t y, y ∈ F t → y ∈ f
  complete : ∀ y, y ∈ f → ∃ s, ∀ t ≥ s, y ∈ F t
lemma near_const {β : Type} (f : Part β) : Near (fun _ => f) f :=
  ⟨fun _ _ h => h, fun _ h => ⟨0, fun _ _ => h⟩⟩
lemma near_bind {β γ : Type} {F : ℕ → Part β} {f : Part β}
    {G : ℕ → β → Part γ} {g : β → Part γ} (hf : Near F f) (hg : ∀ x, Near (fun t => G t x) (g x)) :
    Near (fun t => (F t).bind (G t)) (f.bind g) := by
  constructor
  · intro t y hy
    obtain ⟨x,hx,hy⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind_iff.mpr ⟨x,hf.sound _ _ hx,(hg x).sound _ _ hy⟩
  · intro y hy
    obtain ⟨x,hx,hy⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨s,hs⟩ := hf.complete _ hx
    obtain ⟨r,hr⟩ := (hg x).complete _ hy
    exact ⟨max s r, fun t ht => Part.mem_bind_iff.mpr ⟨x,hs t (by omega),hr t (by omega)⟩⟩
lemma near_search {F : ℕ → ℕ → Part Bool} {f : ℕ → Part Bool} (hf : ∀ x, Near (fun t => F t x) (f x)) :
    Near (fun t => Nat.rfind (F t)) (Nat.rfind f) := by
  constructor
  · intro t y hy
    obtain ⟨hp,hm⟩ := Nat.mem_rfind.mp hy
    exact Nat.mem_rfind.mpr ⟨(hf y).sound _ _ hp, fun h => (hf _).sound _ _ (hm h)⟩
  · intro y hy
    obtain ⟨hp,hm⟩ := Nat.mem_rfind.mp hy
    have hb (n : ℕ) (hn : n ≤ y) : ∃ s, ∀ t ≥ s, ∀ m < n, false ∈ F t m := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨l,hl⟩ := ih (by omega)
        obtain ⟨r,hr⟩ := (hf n).complete _ (hm (by omega))
        refine ⟨max l r, fun t ht m hm' => ?_⟩
        by_cases e : m = n
        · subst m; exact hr _ (by omega)
        · exact hl _ (by omega) _ (by omega)
    obtain ⟨s,hs⟩ := (hf y).complete _ hp
    obtain ⟨r,hr⟩ := hb y (by rfl)
    exact ⟨max s r, fun t ht => Nat.mem_rfind.mpr ⟨hs _ (by omega), fun h => hr _ (by omega) _ h⟩⟩

def Approx {α β : Type} [Primcodable α] [Primcodable β] (A : Set ℕ) (f : α →. β) : Prop :=
  ∃ F : List ℕ × α →. β, Partrec F ∧ ∀ x, Near (fun t => F (bits A t, x)) (f x)

namespace Approx
variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] {A : Set ℕ}

lemma ofPart {f : α →. β} (hf : Partrec f) : Approx A f :=
  ⟨fun p => f p.2, hf.comp Computable.snd, fun x => near_const (f x)⟩
lemma cong {f g : α →. β} (hf : Approx A f) (h : ∀ x, f x = g x) : Approx A g := (funext h) ▸ hf
lemma comp {f : β →. γ} {g : α → β} (hf : Approx A f) (hg : Computable g) : Approx A (fun x => f (g x)) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨fun p => F (p.1, g p.2), hF.comp (Computable.fst.pair (hg.comp Computable.snd)), fun x => h (g x)⟩
lemma bind {f : α →. β} {g : α × β →. γ} (hf : Approx A f) (hg : Approx A g) :
    Approx A (fun x => (f x).bind (fun y => g (x,y))) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun p => (F p).bind (fun y => G (p.1,p.2,y)), hF.bind ?_, fun x => near_bind (h x) (fun y => k (x,y))⟩
  exact (hG.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
lemma map {f : α →. β} {g : α × β → γ} (hf : Approx A f) (hg : Computable g) :
    Approx A (fun x => (f x).map (fun y => g (x,y))) := by
  simpa only [Part.bind_some_eq_map] using hf.bind (ofPart (f := fun p => Part.some (g p)) hg.partrec)
lemma zip {f : α →. β} {g : α →. γ} (hf : Approx A f) (hg : Approx A g) :
    Approx A (fun x => (f x).bind fun y => (g x).map (y,·)) :=
  hf.bind ((hg.comp Computable.fst).map ((Computable.snd.comp Computable.fst).pair Computable.snd))
lemma search {f : α × ℕ →. Bool} (hf : Approx A f) : Approx A (fun x => Nat.rfind (fun n => f (x,n))) := by
  obtain ⟨F,hF,h⟩ := hf
  refine ⟨fun p => Nat.rfind (fun n => F (p.1,p.2,n)), Partrec.rfind ?_, fun x => near_search (fun n => h (x,n))⟩
  exact (hF.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
lemma recNat {l : α → ℕ} {f : α →. β} {g : α × ℕ × β →. β}
    (hl : Computable l) (hf : Approx A f) (hg : Approx A g) :
    Approx A (fun x => (l x).rec (f x) (fun i q => q.bind fun y => g (x,i,y))) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun p => (l p.2).rec (F p) (fun i q => q.bind fun y => G (p.1,p.2,i,y)),
    Partrec.nat_rec (h := fun p q => G (p.1,p.2,q)) (hl.comp Computable.snd) hF ?_, fun x => ?_⟩
  · exact (hG.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
  · dsimp only
    induction l x with
    | zero => exact h x
    | succ n ih => exact near_bind ih (fun y => k (x,n,y))
lemma bit (A : Set ℕ) : Approx A (characteristic A) := by
  refine ⟨fun p => Part.ofOption (p.1[p.2]?), Computable.ofOption Computable.list_getElem?, fun x => ?_⟩
  constructor
  · intro t y hy
    change y ∈ Part.ofOption ((bits A t)[x]?) at hy
    rw [bits_get] at hy
    by_cases hx : x < t
    · simpa [hx, characteristic, PFun.lift] using hy
    · simp [hx] at hy
  · intro y hy
    refine ⟨x+1, fun t ht => ?_⟩
    change y ∈ Part.ofOption ((bits A t)[x]?)
    rw [bits_get, if_pos (by omega)]
    simpa [characteristic, PFun.lift] using hy

lemma casesRight {s : α → β ⊕ γ} {f : α × β → δ} {g : α × γ →. δ}
    (hs : Computable s) (hf : Computable f) (hg : Approx A g) :
    Approx A (fun a => Sum.casesOn (s a) (fun b => Part.some (f (a,b))) (fun c => g (a,c))) := by
  obtain ⟨G,hG,hn⟩ := hg
  refine ⟨fun p => Sum.casesOn (s p.2) (fun b => Part.some (f (p.2,b))) (fun c => G (p.1,p.2,c)), ?_, fun a => ?_⟩
  · exact Partrec.sumCasesOn_right (hs.comp Computable.snd)
      (hf.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
      (hG.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂
  · dsimp only
    rcases s a with b|c
    · exact near_const _
    · exact hn (a,c)

lemma fix_form {β γ : Type} (f : β →. γ ⊕ β) (a : β) :
    let F : ℕ → Part (γ ⊕ β) := fun n => n.rec (Part.some (Sum.inr a))
      (fun _ q => q.bind fun s => Sum.casesOn s (fun _ => Part.some s) f)
    ((Nat.rfind fun n => (F n).map (fun s => Sum.casesOn s (fun _ => true) (fun _ => false))).bind fun n =>
      (F n).bind fun s => Sum.casesOn s Part.some (fun _ => Part.none)) = PFun.fix f a := by
  intro F
  apply Part.ext
  intro b
  apply Iff.trans _ (Partrec.fix_aux f a b)
  rw [Part.mem_bind_iff]
  apply exists_congr
  intro n
  refine and_congr (Nat.mem_rfind.trans (and_congr ?_ ?_)) ?_
  · simp [Part.mem_map_iff, F]
  · constructor <;> intro H m hm
    · specialize H hm
      simpa [Part.mem_map_iff, F] using H
    · simpa [Part.mem_map_iff, F] using H hm
  · simp [F]

set_option maxHeartbeats 2000000 in
lemma fix {f : α × β →. γ ⊕ β} (hf : Approx A f) : Approx A (fun p : α × β => PFun.fix (fun s => f (p.1,s)) p.2) := by
  let F (p : α × β) (n : ℕ) : Part (γ ⊕ β) := n.rec (Part.some (Sum.inr p.2))
    (fun _ q => q.bind fun s => Sum.casesOn s (fun _ => Part.some s) (fun t => f (p.1,t)))
  let fst := @Computable.fst
  let snd := @Computable.snd
  let G (p : ((α × β) × ℕ) × ℕ × (γ ⊕ β)) : Part (γ ⊕ β) :=
    Sum.casesOn p.2.2 (fun _ => Part.some p.2.2) (fun t => f (p.1.1.1,t))
  have hG : Approx A G := casesRight
    (s := fun p : ((α × β) × ℕ) × ℕ × (γ ⊕ β) => p.2.2)
    (f := fun p : (((α × β) × ℕ) × ℕ × (γ ⊕ β)) × γ => p.1.2.2)
    (g := fun p : (((α × β) × ℕ) × ℕ × (γ ⊕ β)) × β => f (p.1.1.1.1,p.2))
    (snd.comp snd) ((snd.comp snd).comp fst) (hf.comp (((fst.comp (fst.comp fst)).comp fst).pair snd))
  have hF : Approx A (fun p : (α × β) × ℕ => F p.1 p.2) :=
    recNat (l := fun p : (α × β) × ℕ => p.2) (f := fun p : (α × β) × ℕ => Part.some (Sum.inr p.1.2)) snd
      (ofPart (Computable.sumInr.comp (snd.comp fst)).partrec) hG
  let P (z : ((α × β) × ℕ) × (γ ⊕ β)) : Bool := Sum.casesOn z.2 (fun _ => true) (fun _ => false)
  have hP : Computable P := Computable.sumCasesOn snd (Computable.const true).to₂ (Computable.const false).to₂
  have hp := hF.map hP
  let N (p : ((α × β) × ℕ) × (γ ⊕ β)) : Part γ := Sum.casesOn p.2 Part.some (fun _ => Part.none)
  have hn : Approx A N :=
    casesRight (s := fun p : ((α × β) × ℕ) × (γ ⊕ β) => p.2)
      (f := fun p : (((α × β) × ℕ) × (γ ⊕ β)) × γ => p.2) snd snd (ofPart Partrec.none)
  exact ((search hp).bind (hF.bind hn)).cong (fun p => fix_form (fun s => f (p.1,s)) p.2)

set_option maxHeartbeats 1000000 in
lemma oracle (B : Set ℕ) (hb : Approx A (characteristic B)) :
    Approx A (fun p : ℕ × ℕ => oracleEval p.1 B p.2) := by
  let G (p : (ℕ × ℕ) × ℕ) : Part (ℕ ⊕ ℕ) :=
    if p.2 % 2 = 0 then Part.some (Sum.inl (p.2/2)) else
      (characteristic B (Nat.unpair (p.2/2)).1).map fun b =>
        Sum.inr (2*Nat.pair (Nat.unpair (p.2/2)).2 b+1)
  have hG : Approx A G := by
    let z : (ℕ × ℕ) × ℕ → ℕ := Prod.snd
    have hc := cpHalf.comp (Computable.snd : Computable z)
    have hu := Computable.unpair.comp hc
    have hg : Approx A (fun p : (ℕ × ℕ) × ℕ => (characteristic B (Nat.unpair (p.2/2)).1).map
        fun b => (Sum.inr (2*Nat.pair (Nat.unpair (p.2/2)).2 b+1) : ℕ ⊕ ℕ)) :=
      (hb.comp (Computable.fst.comp hu)).map (Computable.sumInr.comp
        (Primrec.nat_double_succ.to_comp.comp (cpPair.comp ((Computable.snd.comp hu).comp Computable.fst) Computable.snd)))
    apply (casesRight
      (cpIf (cpEven.comp (Computable.snd : Computable z)) (Computable.sumInl.comp hc) (Computable.const (Sum.inr ())))
      (Computable.sumInl.comp (Computable.snd : Computable (Prod.snd : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ)))
      (hg.comp (Computable.fst : Computable (Prod.fst : (((ℕ × ℕ) × ℕ) × Unit) → ((ℕ × ℕ) × ℕ))))).cong
    intro p
    by_cases hp : p.2 % 2 = 0 <;> simp [G,hp]
  let H (p : ℕ × ℕ) : Part (ℕ ⊕ ℕ) := (U p.1 p.2).bind fun z => G (p,z)
  have hh : Approx A H := (ofPart cpEval).bind hG
  have he (e s : ℕ) : H (e,s) = move e B s := by
    unfold H move
    rw [← Part.bind_some_eq_map]
    apply congrArg ((U e s).bind)
    funext z
    by_cases hh' : z % 2 = 0 <;> simp [G, hh', characteristic,PFun.lift]
  apply ((fix hh).comp (Computable.fst.pair (Primrec.nat_double.to_comp.comp Computable.snd))).cong
  intro p
  change PFun.fix (fun s => H (p.1,s)) (2*p.2) = PFun.fix (move p.1 B) (2*p.2)
  rw [funext (he p.1)]

lemma ofRI {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {characteristic A} f) : Approx A f := by
  induction hf with
  | zero => exact ofPart (Partrec.nat_iff.mpr Nat.Partrec.zero)
  | succ => exact ofPart (Partrec.nat_iff.mpr Nat.Partrec.succ)
  | left => exact ofPart (Partrec.nat_iff.mpr Nat.Partrec.left)
  | right => exact ofPart (Partrec.nat_iff.mpr Nat.Partrec.right)
  | oracle g hg => exact (Set.mem_singleton_iff.mp hg).symm ▸ bit A
  | pair hf hg ihf ihg =>
    apply ((ihf.zip ihg).map (cpPair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))).cong
    intro n
    simp [Seq.seq, Part.map_bind, Function.comp_def, Part.map_map, Part.map_eq_map]
  | comp hf hg ihf ihg => exact ihg.bind (ihf.comp Computable.snd)
  | prec hf hg ihf ihg =>
    exact recNat (Computable.snd.comp Computable.unpair) (ihf.comp (Computable.fst.comp Computable.unpair))
      (ihg.comp (cpPair.comp (Computable.fst.comp (Computable.unpair.comp Computable.fst))
        (cpPair.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))
  | rfind hf ih => exact search ((ih.comp cpPair).map (cpEq Computable.snd (Computable.const 0)))

lemma code {f : α →. ℕ} (hf : Approx A f) : ∃ c : Code, ∀ x y,
    y ∈ f x ↔ ∃ t, trial (Nat.pair (encode c) (encode x)) (bits A t) = Option.some y := by
  obtain ⟨F,hF,hN⟩ := hf
  obtain ⟨c,hc⟩ := Code.exists_code.mp hF
  refine ⟨c, fun x y => ?_⟩
  have he (l : List ℕ) : U (encode c) (Nat.pair (encode l) (encode x)) = F (l,x) := by
    rw [U_encode, hc]
    change Part.bind (decode (α := List ℕ × α) (encode (l,x))) (fun a => (F a).map encode) = _
    simp [Part.map_id']
  rw [trial_spec]
  simp only [Nat.unpair_pair, he]
  exact ⟨fun h => let ⟨n,hn⟩ := (hN x).complete y h; ⟨n,hn n (by rfl)⟩,
    fun ⟨n,hn⟩ => (hN x).sound n y hn⟩
lemma ordinary {f : α →. ℕ} (hf : Approx A f) (hA : Computable (membershipBit A)) : Partrec f := by
  obtain ⟨c,hc⟩ := hf.code
  have hp : Partrec (fun x : α => Nat.rfindOpt fun t => trial (Nat.pair (encode c) (encode x)) (bits A t)) :=
    Partrec.rfindOpt (cpTrial.comp (cpPair.comp (Computable.const _) (Computable.encode.comp Computable.fst))
      ((cpBits hA).comp Computable.snd)).to₂
  apply hp.of_eq
  intro x
  apply Part.ext
  intro y
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Nat.rfindOpt_spec h
    exact (hc x y).mpr ⟨t,ht⟩
  · intro h
    obtain ⟨t,ht⟩ := (hc x y).mp h
    have hd : (Nat.rfindOpt (fun n => trial (Nat.pair (encode c) (encode x)) (bits A n))).Dom :=
      Nat.rfindOpt_dom.mpr ⟨t,y,ht⟩
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hz
    exact (Part.mem_unique ((hc x z).mpr ⟨k,hk⟩) h) ▸ hz
end Approx

noncomputable def jump (A : Set ℕ) : Set ℕ := {p | ∃ t y, trial p (bits A t) = Option.some y}
lemma jump_index : ∃ i : ℕ, ∀ A : Set ℕ, relativeCE i A = jump A := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (cpEngine (g := id) Computable.id).partrec)
  refine ⟨encode c, fun A => Set.ext fun p => ?_⟩
  change (oracleEval (encode c) A p).Dom ↔ _
  apply engine_dom (g := id)
  funext s
  exact (U_encode c s).trans (congrFun hc s)
lemma Approx.dom_jump {A : Set ℕ} {α : Type} [Primcodable α] {f : α →. ℕ} (hf : Approx A f) :
    ∃ g : α → ℕ, Computable g ∧ ∀ x, g x ∈ jump A ↔ (f x).Dom := by
  obtain ⟨c,hc⟩ := hf.code
  refine ⟨fun x => Nat.pair (encode c) (encode x), cpPair.comp (Computable.const _) Computable.encode, fun x => ?_⟩
  simp only [jump, Set.mem_ofPred_eq, Part.dom_iff_mem, hc]
  exact exists_comm
lemma fixed_approx {A : Set ℕ} {f : ℕ × ℕ →. ℕ} (hf : Approx A f) :
    ∃ j, ∀ x, oracleEval j A x = f (j,x) := by
  obtain ⟨c,hc⟩ := hf.code
  let g (j x : ℕ) := Nat.pair (encode c) (Nat.pair j x)
  have hg : Computable₂ g := cpPair.comp (Computable.const _) cpPair
  obtain ⟨q,hq⟩ := Code.fixed_point₂ (f := fun q s => Part.some (engine (g (encode q)) s))
    ((cpEngine₂ hg).comp (Computable.encode.comp Computable.fst) Computable.snd).partrec.to₂
  let j := encode q
  have hj : U j = fun s => Part.some (engine (g j) s) := by
    funext s
    exact (U_encode q s).trans (congrFun hq s)
  refine ⟨j,fun x => Part.ext fun y => ?_⟩
  have h (y : ℕ) : y ∈ f (j,x) ↔ ∃ t, trial (g j x) (bits A t) = Option.some y := hc (j,x) y
  constructor
  · intro hy
    exact (h y).mpr (engine_sound hj hy)
  · intro hy
    obtain ⟨t,ht⟩ := (h y).mp hy
    obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp ((engine_dom hj A x).mpr ⟨t,y,ht⟩)
    exact (Part.mem_unique ((h z).mpr (engine_sound hj hz)) hy) ▸ hz

@[simp] lemma bit_empty (x : ℕ) : membershipBit ∅ x = 0 := bit_no (Set.notMem_empty x)
lemma cpEmpty : Computable (membershipBit ∅) := (Computable.const 0).of_eq fun x => (bit_empty x).symm
@[simp] lemma left_in (A B : Set ℕ) (x : ℕ) : 2*x ∈ setJoin A B ↔ x ∈ A := by simp [setJoin]
@[simp] lemma right_in (A B : Set ℕ) (x : ℕ) : 2*x+1 ∈ setJoin A B ↔ x ∈ B := by simp [setJoin, odd_mod, unhalf_odd]
lemma join_bit (A B : Set ℕ) (x : ℕ) : membershipBit (setJoin A B) x =
    if x % 2 = 0 then membershipBit A (x/2) else membershipBit B (x/2) := by
  split <;> rename_i h
  · apply bit_congr; simp [setJoin,h]
  · apply bit_congr; simp [setJoin,h]

lemma riComp {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} {g : ℕ → ℕ} (hf : RecursiveIn O f) (hg : Computable g) :
    RecursiveIn O (fun x => f (g x)) := by
  have h := (RecursiveIn.iff_nat.mp hf).comp (Partrec.nat_iff.mp hg.partrec).recursiveIn
  apply (RecursiveIn.iff_nat.mpr h).of_eq
  intro x
  exact Part.bind_some _ _
lemma ciComb {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) (hh : Computable₂ h) :
    ComputableIn O (fun x => h (f x) (g x)) := by
  have hp := (RecursiveIn.iff_nat.mp hf).pair (RecursiveIn.iff_nat.mp hg)
  have h' := (hh.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec
  have h'' := (Partrec.nat_iff.mp h').recursiveIn.comp hp
  apply (RecursiveIn.iff_nat.mpr h'').of_eq
  intro x
  change (Nat.pair <$> Part.some (f x) <*> Part.some (g x)).bind
    (fun a => Part.some (h a.unpair.1 a.unpair.2)) = Part.some (h (f x) (g x))
  simp [Seq.seq]
set_option maxHeartbeats 1000000 in
lemma ciSelect {O : Set (ℕ →. ℕ)} {p : ℕ → Prop} [DecidablePred p] {f g : ℕ → ℕ}
    (hp : Computable (fun x => decide (p x))) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun x => if p x then f x else g x) := by
  let k (x a : ℕ) := if p x then a.unpair.1 else a.unpair.2
  have hk : Computable₂ k := cpIf (hp.comp Computable.fst) (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have h := ciComb (O := O) Computable.id.computableIn (ciComb hf hg cpPair) hk
  exact h.recursiveIn.of_eq (fun x => by change Part.some (k x (Nat.pair (f x) (g x))) = _; simp [k])
lemma manyOne {A B : Set ℕ} {g : ℕ → ℕ} (hg : Computable g) (h : ∀ x, x ∈ A ↔ g x ∈ B) :
    TuringReducible (characteristic A) (characteristic B) :=
  (riComp (TuringReducible.refl (characteristic B)) hg).of_eq (fun x => congrArg Part.some (bit_congr (h x)).symm)
lemma joinL (A B : Set ℕ) : TuringReducible (characteristic A) (characteristic (setJoin A B)) :=
  manyOne Primrec.nat_double.to_comp (fun x => (left_in A B x).symm)
lemma joinR (A B : Set ℕ) : TuringReducible (characteristic B) (characteristic (setJoin A B)) :=
  manyOne Primrec.nat_double_succ.to_comp (fun x => (right_in A B x).symm)
lemma joinUnder {A B C : Set ℕ} (ha : TuringReducible (characteristic A) (characteristic C))
    (hb : TuringReducible (characteristic B) (characteristic C)) : TuringReducible (characteristic (setJoin A B)) (characteristic C) := by
  have h₁ : ComputableIn {characteristic C} (fun x => membershipBit A (x/2)) := riComp (f := characteristic A) ha cpHalf
  have h₂ : ComputableIn {characteristic C} (fun x => membershipBit B (x/2)) := riComp (f := characteristic B) hb cpHalf
  exact (ciSelect cpEven h₁ h₂).recursiveIn.of_eq (fun x => congrArg Part.some (join_bit A B x).symm)
lemma finiteUnder {A B : Set ℕ} (n : ℕ) (h : ∀ x ≥ n, membershipBit A x = membershipBit B x) :
    TuringReducible (characteristic A) (characteristic B) := by
  have hl (k : ℕ) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ x < k, g x = membershipBit A x := by
    induction k with
    | zero => exact ⟨_, Computable.const 0, by simp⟩
    | succ k ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      refine ⟨fun x => if x = k then membershipBit A k else g x,
        cpIf (cpEq Computable.id (Computable.const k)) (Computable.const _) hg, ?_⟩
      intro x hx
      by_cases he : x = k
      · simp [he]
      · simp [he,hg' x (by omega)]
  obtain ⟨g,hg,hg'⟩ := hl n
  have hlt : Computable (fun x => decide (x < n)) := (Primrec.nat_lt.comp Primrec.id (Primrec.const n)).computablePred.decide
  have hb : ComputableIn {characteristic B} (membershipBit B) := TuringReducible.refl (characteristic B)
  apply (ciSelect hlt hg.computableIn hb).recursiveIn.of_eq
  intro x
  change Part.some (if x < n then g x else membershipBit B x) = Part.some (membershipBit A x)
  split <;> rename_i hx
  · rw [hg' x hx]
  · rw [h x (by omega)]
lemma computable_of_bot {A : Set ℕ} (h : TuringReducible (characteristic A) (characteristic ∅)) : Partrec (characteristic A) := by
  have hh : characteristic ∅ = fun _ => Part.some 0 := funext fun x => congrArg Part.some (bit_empty x)
  rw [hh] at h
  exact h.partrec_of_const

noncomputable def guardZero (z : ℕ) : Part ℕ := if z = 0 then Part.some 0 else Part.none
lemma prGuard : Partrec guardZero := by
  refine (Partrec.cond (cpEq Computable.id (Computable.const 0)) (Computable.const 0).partrec Partrec.none).of_eq ?_
  intro z
  by_cases h : z = 0 <;> simp [guardZero,h]
lemma jump_strict (A : Set ℕ) : ¬ TuringReducible (characteristic (jump A)) (characteristic A) := by
  intro h
  let f (x : ℕ) := (characteristic (jump A) (Nat.pair x x)).bind guardZero
  have hf : Approx A f := ((Approx.ofRI (RecursiveIn.iff_nat.mp h)).comp (cpPair.comp Computable.id Computable.id)).bind
    (Approx.ofPart (prGuard.comp Computable.snd))
  obtain ⟨c,hc⟩ := hf.code
  let e := encode c
  have hdiag : (f e).Dom ↔ Nat.pair e e ∈ jump A := by
    change (f e).Dom ↔ ∃ t y, trial (Nat.pair e e) (bits A t) = Option.some y
    simp only [Part.dom_iff_mem, hc]
    exact exists_comm
  have hn : (f e).Dom ↔ Nat.pair e e ∉ jump A := by
    change ((Part.some (membershipBit (jump A) (Nat.pair e e))).bind guardZero).Dom ↔ _
    rw [Part.bind_some]
    by_cases hmem : Nat.pair e e ∈ jump A <;> simp [hmem,guardZero,bit_yes,bit_no]
  tauto

lemma cei {f : ℕ →. ℕ} (hf : Partrec f) : ∃ e, ∀ A : Set ℕ, relativeCE e A = PFun.Dom f := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp ((hf.comp cpHalf).map
    (Primrec.nat_double.to_comp.comp Computable.snd).to₂))
  refine ⟨encode c,fun A => ?_⟩
  have hh : oracleEval (encode c) A = f := by
    funext x
    apply Part.ext
    intro y
    change y ∈ PFun.fix (move (encode c) A) (2*x) ↔ _
    refine (PFun.mem_fix_iff (f := move (encode c) A)).trans ?_
    have hs : move (encode c) A (2*x) = (f x).map Sum.inl := by
      unfold move
      rw [U_encode, congrFun hc]
      simp [Part.map_map, Function.comp_def]
    simp [hs, Part.mem_map_iff]
  simp [relativeCE,hh]

abbrev K := jump ∅
abbrev Cfull := setJoin K (jump K)
abbrev W (a : ℕ) := relativeCE a ∅
lemma jump_domW : ∃ m : ℕ × ℕ → ℕ, Computable m ∧ ∀ a x, m (a,x) ∈ K ↔ x ∈ W a := by
  obtain ⟨m,hm,hh⟩ := (Approx.oracle ∅ (Approx.bit ∅)).dom_jump
  exact ⟨m,hm,fun a x => hh (a,x)⟩
lemma evalOrd {B : Set ℕ} (hB : Partrec (characteristic B)) (e : ℕ) : Partrec (oracleEval e B) :=
  ((Approx.oracle B (Approx.ofPart (A := ∅) hB)).comp ((Computable.const e).pair Computable.id)).ordinary cpEmpty
lemma domUnderK {f : ℕ →. ℕ} (hf : Partrec f) : TuringReducible (characteristic (PFun.Dom f)) (characteristic K) := by
  obtain ⟨m,hm,h⟩ := (Approx.ofPart (A := ∅) hf).dom_jump
  exact manyOne hm (fun x => (h x).symm)

def Good (a b : ℕ) : Prop := ∀ x, membershipBit (W a) x ≠ membershipBit (W b) x
lemma good_iff (a b : ℕ) : Good a b ↔ ∀ x, x ∈ W a ↔ x ∉ W b := by
  unfold Good
  apply forall_congr'
  intro x
  by_cases ha : x ∈ W a <;> by_cases hb : x ∈ W b <;> simp [ha,hb,bit_yes,bit_no]
lemma hasGood_of_rec {a : ℕ} (ha : Partrec (characteristic (W a))) : ∃ b, Good a b := by
  obtain ⟨b,hb⟩ := cei (ha.bind (prGuard.comp Computable.snd).to₂)
  refine ⟨b,(good_iff a b).mpr fun x => ?_⟩
  rw [show W b = _ from hb ∅]
  change x ∈ W a ↔ ¬ ((characteristic (W a) x).bind guardZero).Dom
  by_cases h : x ∈ W a <;> simp [characteristic,PFun.lift,guardZero,h,bit_yes,bit_no]
lemma hasRec_of_good {a b : ℕ} (h : Good a b) : Partrec (characteristic (W a)) := by
  have prW (i : ℕ) : Partrec (oracleEval i ∅) := evalOrd cpEmpty.partrec i
  have ha : REPred (fun x => x ∈ W a) := (prW a).dom_re
  have hb : REPred (fun x => x ∉ W a) := (prW b).dom_re.of_eq fun x => by
    change x ∈ W b ↔ x ∉ W a
    exact (good_iff b a).mp (fun x => Ne.symm (h x)) x
  classical
  have hp := (ComputablePred.computable_iff_re_compl_re').mpr ⟨ha,hb⟩
  have hc : Computable (fun x => if x ∈ W a then (1 : ℕ) else 0) := cpIf hp.decide (Computable.const 1) (Computable.const 0)
  exact hc.partrec.of_eq (fun x => by by_cases he : x ∈ W a <;> simp [characteristic,PFun.lift,he,bit_yes,bit_no])

noncomputable def miss (p : ℕ × ℕ) : Part ℕ := Nat.rfind (fun x => Part.some (decide (membershipBit (W p.1) x = membershipBit (W p.2) x)))
lemma miss_dom (a b : ℕ) : (miss (a,b)).Dom ↔ ¬Good a b := by
  classical
  refine (Nat.rfind_dom (p := (fun x => Part.some (decide (membershipBit (W a) x = membershipBit (W b) x))))).trans ?_
  simp [Good]
noncomputable def scan (a n : ℕ) : Part ℕ := n.rec (Part.some 0) (fun i q => q.bind fun _ => miss (a,i))
lemma scan_dom (a n : ℕ) : (scan a n).Dom ↔ ∀ t < n, ¬Good a t := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change ((scan a n).bind fun _ => miss (a,n)).Dom ↔ _
    rw [Part.bind_dom]
    simp only [miss_dom, exists_prop, ih]
    constructor
    · rintro ⟨h₁,h₂⟩ t ht
      by_cases e : t = n
      · simpa [e] using h₂
      · exact h₁ t (by omega)
    · intro h
      exact ⟨fun t ht => h t (by omega), h n (by omega)⟩

lemma flags (m : ℕ × ℕ → ℕ) (hm : Computable m)
    (hmem : ∀ a x, m (a,x) ∈ K ↔ x ∈ W a) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧ ∀ a x, g (a,x) ∈ jump K ↔ ∀ t ≤ x, ¬Good a t := by
  have hW : Approx K (fun p : ℕ × ℕ => characteristic (W p.1) p.2) :=
    ((Approx.bit K).comp hm).cong (fun ⟨a,x⟩ => congrArg Part.some (bit_congr (hmem a x)))
  let f0 (p : (ℕ × ℕ) × ℕ) := (p.1.1,p.2)
  let f1 (p : (ℕ × ℕ) × ℕ) := (p.1.2,p.2)
  have h0 : Computable f0 := (Computable.fst.comp Computable.fst).pair Computable.snd
  have h1 : Computable f1 := (Computable.snd.comp Computable.fst).pair Computable.snd
  have htest : Approx K (fun p : (ℕ × ℕ) × ℕ => Part.some (decide (membershipBit (W p.1.1) p.2 = membershipBit (W p.1.2) p.2))) := by
    apply ((((hW.comp h0).zip (hW.comp h1)).map (cpEq (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).cong
    intro p
    simp [characteristic,PFun.lift,f0,f1]
  have hmiss : Approx K miss := Approx.search htest
  have ho : Approx K (fun p : ℕ × ℕ => scan p.1 (p.2+1)) := by
    exact Approx.recNat (g := fun z : (ℕ × ℕ) × ℕ × ℕ => miss (z.1.1,z.2.1))
      (Computable.succ.comp Computable.snd) (Approx.ofPart (f := fun _ : ℕ × ℕ => Part.some 0) (Computable.const 0).partrec)
      (hmiss.comp ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)))
  obtain ⟨g,hg,h⟩ := ho.dom_jump
  refine ⟨g,hg,fun a x => ?_⟩
  rw [h (a,x), scan_dom]
  simp only [Nat.lt_succ_iff]

noncomputable def chosen (a b : ℕ) : Set ℕ := by
  classical
  exact {x | if (∀ t ≤ x, ¬ Good a t) then x ∈ W a else if (∀ t ≤ x, ¬ Good b t) then x ∈ W b else x ∈ K}
lemma chosen_bit (a b x : ℕ) (r s : ℕ)
    (hr : r = 1 ↔ ∀ t ≤ x, ¬ Good a t) (hs : s = 1 ↔ ∀ t ≤ x, ¬ Good b t) :
    (if r = 1 then membershipBit (W a) x else if s = 1 then membershipBit (W b) x else membershipBit K x) = membershipBit (chosen a b) x := by
  classical
  by_cases h₀ : r = 1
  · simp only [if_pos h₀]
    exact bit_congr (by simp only [chosen, Set.mem_ofPred_eq, if_pos (hr.mp h₀)])
  · by_cases h₁ : s = 1
    · simp only [if_neg h₀,if_pos h₁]
      exact bit_congr (by simp only [chosen, Set.mem_ofPred_eq, if_neg (mt hr.mpr h₀), if_pos (hs.mp h₁)])
    · simp only [if_neg h₀,if_neg h₁]
      exact bit_congr (by simp only [chosen, Set.mem_ofPred_eq, if_neg (mt hr.mpr h₀), if_neg (mt hs.mpr h₁)])
lemma chosen_first {a b : ℕ} (ha : ¬ ∃ t, Good a t) : chosen a b = W a := by
  have h (x : ℕ) : ∀ t ≤ x, ¬ Good a t := fun t _ ht => ha ⟨t,ht⟩
  ext x
  simp only [chosen, Set.mem_ofPred_eq, if_pos (h x)]
lemma chosen_second {a b t : ℕ} (ha : Good a t) (hb : ¬ ∃ u, Good b u) (x : ℕ) (hx : t ≤ x) :
    membershipBit (chosen a b) x = membershipBit (W b) x := by
  have h₀ : ¬ ∀ v ≤ x, ¬ Good a v := fun h => h t hx ha
  have h₁ : ∀ v ≤ x, ¬ Good b v := fun v _ h => hb ⟨v,h⟩
  exact bit_congr (by simp only [chosen, Set.mem_ofPred_eq, if_neg h₀, if_pos h₁])
lemma chosen_third {a b t u : ℕ} (ha : Good a t) (hb : Good b u) (x : ℕ) (hx : max t u ≤ x) :
    membershipBit (chosen a b) x = membershipBit K x := by
  have h₀ : ¬ ∀ v ≤ x, ¬ Good a v := fun h => h t (by omega) ha
  have h₁ : ¬ ∀ v ≤ x, ¬ Good b v := fun h => h u (by omega) hb
  exact bit_congr (by simp only [chosen, Set.mem_ofPred_eq, if_neg h₀, if_neg h₁])

set_option maxHeartbeats 1000000 in
lemma approx_chosen (a b : ℕ → ℕ) (ha : Computable a) (hb : Computable b) :
    Approx Cfull (fun p : ℕ × ℕ => characteristic (chosen (a p.1) (b p.1)) p.2) := by
  obtain ⟨m,hm,hmem⟩ := jump_domW
  obtain ⟨g,hg,hflags⟩ := flags m hm hmem
  let A (p : ℕ × ℕ) := (a p.1,p.2)
  let B (p : ℕ × ℕ) := (b p.1,p.2)
  have hA : Computable A := (ha.comp Computable.fst).pair Computable.snd
  have hB : Computable B := (hb.comp Computable.fst).pair Computable.snd
  have hv (i : ℕ × ℕ) : membershipBit Cfull (2 * m i) = membershipBit (W i.1) i.2 :=
    bit_congr ((left_in K (jump K) (m i)).trans (hmem i.1 i.2))
  have hF (i : ℕ × ℕ) : membershipBit Cfull (2 * g i + 1) = 1 ↔ ∀ t ≤ i.2, ¬Good i.1 t :=
    (bit_one _ _).trans ((right_in K (jump K) (g i)).trans (hflags i.1 i.2))
  have va : Approx Cfull (fun p : ℕ × ℕ => Part.some (membershipBit (W (a p.1)) p.2)) :=
    ((Approx.bit Cfull).comp (Primrec.nat_double.to_comp.comp (hm.comp hA))).cong (fun p => congrArg Part.some (hv (A p)))
  have vb : Approx Cfull (fun p : ℕ × ℕ => Part.some (membershipBit (W (b p.1)) p.2)) :=
    ((Approx.bit Cfull).comp (Primrec.nat_double.to_comp.comp (hm.comp hB))).cong (fun p => congrArg Part.some (hv (B p)))
  have vk : Approx Cfull (fun p : ℕ × ℕ => Part.some (membershipBit K p.2)) :=
    ((Approx.bit Cfull).comp (Primrec.nat_double.to_comp.comp Computable.snd)).cong
      (fun p => congrArg Part.some (bit_congr (left_in K (jump K) p.2)))
  have fa := (Approx.bit Cfull).comp (Primrec.nat_double_succ.to_comp.comp (hg.comp hA))
  have fb := (Approx.bit Cfull).comp (Primrec.nat_double_succ.to_comp.comp (hg.comp hB))
  have select {r f s : ℕ × ℕ → ℕ} (hr : Approx Cfull (fun p => Part.some (r p)))
      (hf : Approx Cfull (fun p => Part.some (f p))) (hs : Approx Cfull (fun p => Part.some (s p))) :
      Approx Cfull (fun p => Part.some (if r p = 1 then f p else s p)) := by
    let fst := @Computable.fst
    let snd := @Computable.snd
    apply (((hr.zip (hf.zip hs)).map
      (cpIf (cpEq (fst.comp snd) (Computable.const 1)) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))).cong
    intro p
    simp
  apply (select fa va (select fb vb vk)).cong
  intro p
  exact congrArg Part.some (chosen_bit (a p.1) (b p.1) p.2 _ _ (hF (A p)) (hF (B p)))

lemma levelTwo (e : ℕ) : reaSet 2 e = setJoin (W e.unpair.1) (relativeCE e.unpair.2 (W e.unpair.1)) := by
  simp [reaSet]
lemma levelTwoUnder (e : ℕ) (h : Partrec (characteristic (W e.unpair.1))) :
    TuringReducible (characteristic (reaSet 2 e)) (characteristic K) := by
  rw [levelTwo]
  exact joinUnder (h.turingReducible) (domUnderK (evalOrd h e.unpair.2))
lemma levelTwoLeft (e : ℕ) : TuringReducible (characteristic (W e.unpair.1)) (characteristic (reaSet 2 e)) := by
  rw [levelTwo]
  apply joinL

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_430078.main := by
  classical
  intro h
  obtain ⟨f,hf,hs⟩ := h 2
  obtain ⟨i,hi⟩ := jump_index
  let e := Nat.pair i i
  have he : reaSet 2 e = Cfull := by simp [levelTwo,e,hi]
  let a (j : ℕ) := (f (e,j)).1.unpair.1
  let b (j : ℕ) := (f (e,j)).2.unpair.1
  have hc := hf.comp ((Computable.const e).pair Computable.id)
  have ha : Computable a := Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp hc))
  have hb : Computable b := Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp hc))
  obtain ⟨j,hj⟩ := fixed_approx (approx_chosen a b ha hb)
  let D := chosen (a j) (b j)
  have hj' : oracleEval j (reaSet 2 e) = characteristic D := by
    rw [he]
    exact funext hj
  have hC : ¬ TuringReducible (characteristic (reaSet 2 e)) (characteristic ∅) := by
    rw [he]
    intro hC
    exact jump_strict ∅ ((joinL K (jump K)).trans hC)
  have hh := hs e j D hj'
  by_cases h₀ : ∃ t, Good (a j) t
  · obtain ⟨t,ht⟩ := h₀
    by_cases h₁ : ∃ u, Good (b j) u
    · obtain ⟨u,hu⟩ := h₁
      have hK : TuringReducible (characteristic K) (characteristic D) :=
        finiteUnder (max t u) (fun x hx => (chosen_third ht hu x hx).symm)
      have hD (h' : TuringReducible (characteristic D) (characteristic ∅)) : False := jump_strict ∅ (hK.trans h')
      have hjoint := (hh hD hC).1.1
      rw [he] at hjoint
      exact jump_strict K ((joinR K (jump K)).trans (hjoint.trans
        (joinUnder (levelTwoUnder _ (hasRec_of_good ht)) (levelTwoUnder _ (hasRec_of_good hu)))))
    · have hB : TuringEquivalent (characteristic D) (characteristic (W (b j))) :=
        ⟨finiteUnder t (chosen_second ht h₁), finiteUnder t (fun x hx => (chosen_second ht h₁ x hx).symm)⟩
      have hD (h' : TuringReducible (characteristic D) (characteristic ∅)) : False :=
        h₁ (hasGood_of_rec (computable_of_bot (hB.2.trans h')))
      exact (hh hD hC).2.2 (hB.1.trans (levelTwoLeft _))
  · have hDset : D = W (a j) := chosen_first h₀
    have hD (h' : TuringReducible (characteristic D) (characteristic ∅)) : False :=
      h₀ (hasGood_of_rec (computable_of_bot (hDset ▸ h')))
    exact (hh hD hC).2.1 (hDset.symm ▸ levelTwoLeft (f (e,j)).1)
