import OMAStatements.S_mo_407021
import Mathlib

-- Problem: mo-407021
-- Upstream: https://mathoverflow.net/questions/407021
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_407021
open OMA.S_mo_407021

variable {D E : Type} {W : S_mo_407021.WellOrder D} {V : S_mo_407021.WellOrder E}

lemma rising (f : D → D) (hf : ∀ {x y}, W.lt x y → W.lt (f x) (f y)) (x : D) :
    ¬ W.lt (f x) x := by
  induction x using W.wf.induction with
  | h x ih => exact fun hx => ih (f x) hx (hf hx)

lemma rigid (A : S_mo_407021.WellOrder D) : ¬ ProperInitEmbed A A := by
  rintro ⟨b, ⟨f⟩⟩
  exact rising (W := A) (fun x => (f.toFun x).val) (fun h => f.strictMono h) b (f.toFun b).property

lemma unique (f g : S_mo_407021.OrderIso W V) (x : D) : f.toFun x = g.toFun x := by
  have inv (e : S_mo_407021.OrderIso W V) {a b} (h : V.lt a b) :
      W.lt (e.invFun a) (e.invFun b) := by
    rcases W.trichotomy (e.invFun a) (e.invFun b) with l | l | l
    · exact l
    · have eq := congrArg e.toFun l
      rw [e.right_inv, e.right_inv] at eq
      exact False.elim (V.irrefl b (eq ▸ h))
    · have rev := e.strictMono l
      rw [e.right_inv, e.right_inv] at rev
      exact False.elim (V.irrefl a (V.trans h rev))
  have no (p q : S_mo_407021.OrderIso W V) (h : V.lt (p.toFun x) (q.toFun x)) : False := by
    have l := inv q h
    rw [q.left_inv] at l
    exact rising (W := W) (fun y => q.invFun (p.toFun y))
      (fun hh => inv q (p.strictMono hh)) x l
  exact (V.trichotomy _ _).resolve_left (no f g) |>.resolve_right (no g f)

abbrev P := ℕ ×ₗ ℕ

def grid : S_mo_407021.WellOrder P :=
  ⟨(· < ·), lt_irrefl, fun h k => lt_trans h k, lt_trichotomy, wellFounded_lt⟩

structure Cuts where
  c : ℕ → P
  pos : ∀ n, 0 < (ofLex (c n)).1
  step : ∀ n, c n < c (n+1)

noncomputable def chart (s : Cuts) (n : ℕ) : ℕ ≃ {x : P // x < s.c n} := by
  letI : Countable P := (ofLex : P ≃ ℕ × ℕ).injective.countable
  letI : Infinite {x : P // x < s.c n} :=
    Infinite.of_injective (fun i : ℕ => (⟨toLex (0,i), Prod.Lex.lt_iff.mpr (.inl (s.pos n))⟩ :
      {x : P // x < s.c n})) (fun _ _ h => congrArg (fun z => (ofLex z.val).2) h)
  exact Classical.choice nonempty_equiv_of_countable

noncomputable def row (s : Cuts) (n : ℕ) : S_mo_407021.WellOrder ℕ where
  lt i j := (chart s n i).val < (chart s n j).val
  irrefl _ := lt_irrefl _
  trans h k := lt_trans h k
  trichotomy i j := (lt_trichotomy (chart s n i).val (chart s n j).val).imp_right
    (Or.imp_left fun e => (chart s n).injective (Subtype.ext e))
  wf := InvImage.wf (fun i => (chart s n i).val) wellFounded_lt

lemma below (s : Cuts) (n : ℕ) : ProperInitEmbed (row s n) grid :=
  ⟨s.c n, ⟨⟨chart s n, fun h => h⟩⟩⟩

lemma cover (s : Cuts) (n : ℕ) (b : P) (h : b ≤ s.c n) :
    Nonempty (OrderEmbed (initSeg grid b) (row s n)) := by
  refine ⟨⟨fun x => (chart s n).symm ⟨x.val, lt_of_lt_of_le x.property h⟩, ?_⟩⟩
  intro x y l
  simp only [row, Equiv.apply_symm_apply]
  exact l

lemma higher (s : Cuts) (n : ℕ) : ProperInitEmbed (row s n) (row s (n+1)) := by
  let e := chart s (n+1)
  let b := e.symm ⟨s.c n, s.step n⟩
  let f := fun i => e.symm ⟨(chart s n i).val, lt_trans (chart s n i).property (s.step n)⟩
  have hb (i) : (row s (n+1)).lt (f i) b := by
    simp only [row, f, b, e, Equiv.apply_symm_apply]
    exact (chart s n i).property
  refine ⟨b, ⟨⟨fun i => ⟨f i, hb i⟩, ?_⟩⟩⟩
  intro i j h
  change (row s (n+1)).lt (f i) (f j)
  simp only [row, f, e, Equiv.apply_symm_apply]
  exact h

noncomputable def sys (s : Cuts) : AdmRecSystem where
  baseDom := ℕ
  base := row s 0
  nextDom := P
  nextAdm := grid
  base_lt_next := below s 0
  RecWO A := ∃ n, A = row s n
  rec_base := ⟨0,rfl⟩
  rec_lt_next := by rintro _ ⟨n,rfl⟩; exact below s n
  rec_closed_succ := by rintro _ ⟨n,rfl⟩; exact ⟨_, ⟨n+1,rfl⟩, higher s n⟩

lemma yes : ∃ S, IsGandy S := by
  let s : Cuts := ⟨fun n => toLex (n+1,0), fun _ => Nat.succ_pos _,
    fun _ => Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _))⟩
  refine ⟨sys s, fun b => ⟨_, ⟨(ofLex b).1,rfl⟩, cover s _ b ?_⟩⟩
  exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _)))

lemma bounded : ∃ S : AdmRecSystem, ¬ IsGandy S ∧
    ∃ b : S.nextDom, ∀ A, S.RecWO A → Nonempty (OrderEmbed A (initSeg S.nextAdm b)) := by
  let s : Cuts := ⟨fun n => toLex (1,n), fun _ => Nat.zero_lt_one,
    fun n => Prod.Lex.right 1 (Nat.lt_succ_self n)⟩
  let b := toLex ((2,0) : ℕ × ℕ)
  have l (n) : s.c n < b := Prod.Lex.left n 0 (by decide : 1 < 2)
  refine ⟨sys s, ?_, b, ?_⟩
  · intro hg
    obtain ⟨A, ⟨n,rfl⟩, ⟨f⟩⟩ := hg b
    apply rigid (initSeg grid b)
    exact ⟨⟨s.c n,l n⟩, ⟨⟨fun x => ⟨⟨(chart s n (f.toFun x)).val,
      lt_trans (chart s n (f.toFun x)).property (l n)⟩,
      (chart s n (f.toFun x)).property⟩, fun h => f.strictMono h⟩⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨⟨fun i => ⟨(chart s n i).val, lt_trans (chart s n i).property (l n)⟩,
      fun h => h⟩⟩


variable {α : Type} (S : AlphaCompSystem α) (X : α → Bool)

lemma finiteEq (Y : α → Bool) (n : ℕ) (h : S.degEq X Y) :
    S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [finNot, iterJump]
    exact ⟨S.jump_mono ih.1, S.jump_mono ih.2⟩

lemma strictJump (b : OrdNot) (v : IsValidNot b) :
    ∀ a, NotLt a b → S.le (S.jump (iterJump S X a)) (iterJump S X b) := by
  induction b with
  | zero => intro a h; cases h
  | succ b ih =>
    rw [IsValidNot] at v
    rw [iterJump]
    intro a h
    cases h with
    | succ_self => exact S.le_refl _
    | succ_trans l => exact S.le_trans (ih v _ l) (S.le_jump _)
  | lim f ih =>
    rw [IsValidNot] at v
    rw [iterJump]
    intro a h
    cases h with
    | lim_mem _ i => exact S.le_trans (ih (i+1) (v.1 _) _ (v.2 i)) (S.join_ub (fun j => iterJump S X (f j)) (i+1))
    | lim_trans i l => exact S.le_trans (ih i (v.1 _) _ l) (S.join_ub (fun j => iterJump S X (f j)) i)

lemma effective {a b} (h : EffLe S a b) : S.le (iterJump S X a) (iterJump S X b) := by
  induction h with
  | zero => exact S.le_refl _
  | succ _ ih => simp only [iterJump]; exact S.jump_mono ih
  | @lim f g r hr u =>
    simp only [iterJump]
    exact S.le_trans (S.join_uni_mono (u X))
      (S.join_reindex (fun i => iterJump S X (g i)) hr)

def enc (f : ℕ → ℕ) (k : ℕ) : Bool := decide (f k.unpair.1 = k.unpair.2)
noncomputable def val := Function.invFun enc

lemma decode (f : ℕ → ℕ) : val (enc f) = f := by
  apply Function.leftInverse_invFun (f := enc)
  intro g h e
  funext i
  have t := congrFun e (Nat.pair i (h i))
  simpa [enc] using t

noncomputable def model : AlphaCompSystem ℕ where
  le A B := ∃ k, ∀ n : ℕ, k ≤ n → val A n ≤ val B n
  le_refl _ := ⟨0,fun _ _ => le_rfl⟩
  le_trans := by
    rintro _ _ _ ⟨k,h⟩ ⟨l,g⟩
    exact ⟨max k l,fun n hn => le_trans (h n (le_of_max_le_left hn)) (g n (le_of_max_le_right hn))⟩
  UniLe F G := ∃ k, ∀ n : ℕ, k ≤ n → ∀ i, val (F i) n ≤ val (G i) n
  uniLe_refl _ := ⟨0,fun _ _ _ => le_rfl⟩
  uniLe_trans := by
    rintro _ _ _ ⟨k,h⟩ ⟨l,g⟩
    exact ⟨max k l,fun n hn i => le_trans (h n (le_of_max_le_left hn) i)
      (g n (le_of_max_le_right hn) i)⟩
  uniLe_const := by rintro _ _ ⟨k,h⟩; exact ⟨k,fun n hn _ => h n hn⟩
  CompFn r := r = id
  compFn_id := rfl
  compFn_comp := by rintro _ _ rfl rfl; rfl
  jump A := enc fun n => val A n + 1
  le_jump A := ⟨0,by intro n _; rw [decode]; exact Nat.le_succ _⟩
  jump_strict := by
    rintro A ⟨k,h⟩
    have t := h k le_rfl
    rw [decode] at t
    exact Nat.not_succ_le_self _ t
  jump_mono := by
    rintro _ _ ⟨k,h⟩
    exact ⟨k,by intro n hn; rw [decode,decode]; exact Nat.succ_le_succ (h n hn)⟩
  uniLe_jump := by
    rintro _ _ ⟨k,h⟩
    exact ⟨k,by intro n hn i; rw [decode,decode]; exact Nat.succ_le_succ (h n hn i)⟩
  join F := enc fun n => (Finset.range (n+1)).sup fun i => val (F i) n
  join_ub F i := by
    refine ⟨i, ?_⟩
    intro n hn
    rw [decode]
    exact Finset.le_sup (f := fun j => val (F j) n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  join_uni_mono := by
    rintro F G ⟨k,h⟩
    refine ⟨k, ?_⟩
    intro n hn
    rw [decode,decode]
    exact Finset.sup_le fun i hi => le_trans (h n hn i)
      (Finset.le_sup (f := fun j => val (G j) n) hi)
  join_reindex := by rintro F _ rfl; exact ⟨0,fun _ _ => le_rfl⟩


lemma rep (n : ℕ) (A : S_mo_407021.WellOrder D) (r : D → ℕ)
    (lt : ∀ x y, A.lt x y ↔ r x < r y)
    (bd : ∀ x, r x < n) (sur : ∀ i, i < n → ∃ x, r x = i) :
    Represents (finNot n) A := by
  induction n generalizing D with
  | zero =>
    rw [finNot, Represents]
    exact fun x => Nat.not_lt_zero _ (bd x)
  | succ n ih =>
    obtain ⟨m,hm⟩ := sur n (Nat.lt_succ_self n)
    rw [finNot, Represents]
    refine ⟨m, ?_, ih (initSeg A m) (fun x => r x.val) (fun x y => lt _ _) ?_ ?_⟩
    · intro x hx
      rcases A.trichotomy x m with h | h | h
      · exact h
      · contradiction
      · have := (lt m x).mp h
        have := bd x
        omega
    · intro x
      exact hm ▸ (lt x.val m).mp x.property
    · intro i hi
      obtain ⟨x,hx⟩ := sur i (by omega)
      exact ⟨⟨x,(lt x m).mpr (by omega)⟩,hx⟩

lemma validFin (n : ℕ) : IsValidNot (finNot n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ih

def seqN (k : ℕ) := OrdNot.lim fun i => finNot (k+i)

lemma validSeq (k : ℕ) : IsValidNot (seqN k) := by
  rw [seqN, IsValidNot]
  exact ⟨fun _ => validFin _, fun _ => NotLt.succ_self _⟩

lemma repSeq (k : ℕ) : Represents (seqN k) natWO := by
  have r (n : ℕ) : Represents (finNot n) (initSeg natWO n) :=
    rep n _ Subtype.val (fun _ _ => Iff.rfl) (fun x => x.property)
      (fun i h => ⟨⟨i,h⟩,rfl⟩)
  rw [seqN, Represents]
  exact ⟨fun i => ⟨_,r (k+i)⟩, fun x => ⟨x+1,_,show x < k+(x+1) by omega,r _⟩⟩

def start := enc (fun _ => 0)

lemma valueFin (m n : ℕ) : val (iterJump model start (finNot m)) n = m := by
  induction m with
  | zero => simp only [finNot, iterJump, start, decode]
  | succ m ih =>
    rw [finNot, iterJump]
    change val (enc fun j => val (iterJump model start (finNot m)) j + 1) n = _
    rw [decode, ih]

lemma valueSeq (k n : ℕ) : val (iterJump model start (seqN k)) n = k+n := by
  rw [seqN, iterJump]
  change val (enc fun j => (Finset.range (j+1)).sup
    fun i => val (iterJump model start (finNot (k+i))) j) n = _
  simp only [decode, valueFin]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  · exact Finset.le_sup (f := fun i => k+i) (Finset.mem_range.mpr (Nat.lt_succ_self n))

end OMA.Aux_mo_407021

open OMA.Aux_mo_407021 in
theorem OMA.solution : type_of% @OMA.S_mo_407021.main := by
  refine ⟨fun W => rigid W, fun f g x => unique f g x, yes, bounded,
    fun S X Y n => finiteEq S X Y n, ?_, ?_, model, start, seqN 0, seqN 1,
    validSeq 0, validSeq 1, repSeq 0, repSeq 1, ?_⟩
  · intro α S X a b v h
    have t := strictJump S X b v a h
    exact ⟨S.le_trans (S.le_jump _) t, fun k => S.jump_strict _ (S.le_trans t k)⟩
  · intro α S X a b h
    exact ⟨effective S X h.1, effective S X h.2⟩
  · intro h
    obtain ⟨k,hk⟩ := h.2
    have t := hk k le_rfl
    rw [valueSeq, valueSeq] at t
    omega
