import OMAStatements.S_circular_numbers_game_isomorphism
import Mathlib

-- Credit: @chelindos-eng (first submitted proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/347654
-- Credit: @a458312 (shorter proof using normalized integer positions and quadratic energy)

/-!
Encode a word by the integer positions of its letters. Consecutive labels
have positive position gaps strictly smaller than the circumference.
Normalize the sum of all positions to that of the initial word. This fixes
the rotation and is preserved when adjacent nonconsecutive letters trade
places. The sum of squares drops at each reverse move, proving reachability.
-/

namespace CycleGame
open OMA.S_circular_numbers_game_isomorphism Equiv Equiv.Perm Finset Relation
variable {n : ℕ}

abbrev Lab (n : ℕ) := Fin (n+1)
abbrev Slot (n : ℕ) := ZMod (n+1)
abbrev Lay (n : ℕ) := Lab n ≃ Slot n
def straight (n : ℕ) : Lay n := (ZMod.finEquiv (n+1)).toEquiv

def cycleOf (p : Lay n) : Perm (Lab n) :=
  (p.trans (Equiv.addRight 1)).trans p.symm

lemma edge (p : Lay n) (x y : Lab n) : cycleOf p x = y ↔ p y = p x + 1 := by
  change p.symm (p x + 1) = y ↔ _
  rw [symm_apply_eq,eq_comm]

lemma plain : cycleOf (straight n) = finRotate (n+1) := by
  ext x : 1
  rw [edge, finRotate_apply]
  rfl

lemma relabel (p : Lay n) (u : Perm (Lab n)) :
    cycleOf (u.trans p) = u⁻¹ * cycleOf p * u := rfl

lemma cycle_ok (hn : 1 ≤ n) (p : Lay n) : (cycleOf p).IsCycle ∧ (cycleOf p).support = univ := by
  have hm : 2 ≤ n+1 := by omega
  let u := p.trans (straight n).symm
  have he : u.trans (straight n) = p := by ext a : 1; exact (straight n).apply_symm_apply (p a)
  rw [← he,relabel,plain]
  constructor
  · simpa using IsCycle.conj (g := u⁻¹) (isCycle_finRotate_of_le hm)
  · ext a
    simp only [mem_support, mem_univ, iff_true, mul_apply]
    change u.symm (finRotate (n+1) (u a)) ≠ a
    rw [ne_eq,symm_apply_eq]
    exact mem_support.mp (show u a ∈ (finRotate (n+1)).support by
      rw [support_finRotate_of_le hm]; exact mem_univ _)

lemma represent (hn : 1 ≤ n) (c : CircPerm n) : ∃ p : Lay n, cycleOf p = c.1 := by
  obtain ⟨cy,fu⟩ := cycle_ok hn (straight n)
  obtain ⟨u,hu⟩ := isConj_iff.mp
    (cy.isConj c.2.1 (by rw [fu,c.2.2]))
  exact ⟨(u⁻¹).trans (straight n),by rw [relabel,inv_inv];exact hu⟩

lemma constant_add {G : Type} (f : Slot n → G) (hf : ∀ i, f (i+1) = f i)
    (i : Slot n) : f i = f 0 := by
  rw [← ZMod.natCast_zmod_val i]
  induction i.val with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ,hf,ih]

lemma shifted {p q : Lay n} (e : cycleOf p = cycleOf q) :
    ∃ c : Slot n, ∀ a, q a - p a = c := by
  let f := fun z => q (p.symm z) - z
  have h : ∀ i, f (i+1) = f i := by
    intro i
    have H := (edge q (p.symm i) (p.symm (i+1))).mp
      (by rw [← e,edge, apply_symm_apply,apply_symm_apply])
    dsimp [f]
    rw [H]
    abel
  exact ⟨f 0,fun a => by simpa [f] using constant_add f h (p a)⟩

/-- Integral lifts choose a representative without picking a cut on the circle. -/
structure Good (p : Lay n) (h : Lab n → ℤ) : Prop where
  cast : ∀ a, (h a : Slot n) = p a
  gap : ∀ i : Fin n, 0 < h i.succ - h i.castSucc ∧ h i.succ - h i.castSucc < (n : ℤ)+1
  total : ∑ a, h a = ∑ a : Lab n, (a.val : ℤ)

abbrev Chosen (n : ℕ) := {p : Lay n // ∃ h, Good p h}

lemma base_good (hn : 1 ≤ n) : Good (straight n) (fun a => (a.val : ℤ)) := by
  refine ⟨fun a => ?_,fun i => ?_,rfl⟩
  · rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (straight n a)
  · simp [Fin.val_succ]; omega

lemma delta {p : Lay n} {h : Lab n → ℤ} (g : Good p h) (i : Fin n) :
    ((p i.succ - p i.castSucc).val : ℤ) = h i.succ - h i.castSucc := by
  rw [← g.cast, ← g.cast, ← Int.cast_sub, ZMod.val_intCast]
  have := g.gap i
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma unique_positions {p q : Lay n} {h k : Lab n → ℤ} (g : Good p h) (t : Good q k)
    (e : ∀ i : Fin n, p i.succ - p i.castSucc = q i.succ - q i.castSucc) : p = q := by
  have fix : ∀ a, h a - k a = h 0 - k 0 := by
    intro a
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have u := delta g i
      rw [e,delta t] at u
      omega
  have fs : ∑ a, (h a - k a) = ∑ _ : Lab n, (h 0 - k 0) := sum_congr rfl fun a _ => fix a
  rw [sum_sub_distrib,g.total,t.total,sub_self,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at fs
  have H := (mul_eq_zero.mp fs.symm).resolve_left (by positivity)
  apply Equiv.ext
  intro a
  rw [← g.cast,← t.cast, sub_eq_zero.mp ((fix a).trans H)]

lemma same_cycle (x y : Chosen n) (e : cycleOf x.val = cycleOf y.val) : x = y := by
  obtain ⟨h,g⟩ := x.property
  obtain ⟨k,t⟩ := y.property
  obtain ⟨c,f⟩ := shifted e
  apply Subtype.ext (unique_positions g t (fun i => ?_))
  rw [sub_eq_iff_eq_add.mp (f i.succ),sub_eq_iff_eq_add.mp (f i.castSucc)]
  abel

/-- For every circular word the total offset is an integral multiple of the circumference. -/
lemma choose_rotation (p : Lay n) : ∃ q : Chosen n, cycleOf q.val = cycleOf p := by
  let d := fun i : Fin n => ((p i.succ - p i.castSucc).val : ℤ)
  let h := Fin.induction (motive := fun _ : Lab n => ℤ) ((p 0).val : ℤ)
    (fun i v => v + d i)
  have cut : ∀ i : Fin n, h i.succ = h i.castSucc + d i := by
    intro i
    unfold h
    rw [Fin.induction_succ]
  have lift : ∀ a, (h a : Slot n) = p a := by
    intro a
    induction a using Fin.induction with
    | zero => exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
    | succ i ih =>
      rw [cut, Int.cast_add,ih]
      dsimp [d]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
  obtain ⟨b,hb⟩ : ((n+1 : ℕ) : ℤ) ∣ (∑ a, h a) - ∑ a : Lab n, (a.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, Int.cast_sum,sub_eq_zero]
    have f : ∀ a : Lab n, ((a.val : ℤ) : Slot n) = straight n a := by
      intro a
      rw [Int.cast_natCast];exact ZMod.natCast_zmod_val (straight n a)
    simp_rw [lift,f]
    exact (p.sum_comp id).trans ((straight n).sum_comp id).symm
  let q := p.trans (Equiv.addRight (-(b : Slot n)))
  have g : Good q (fun a => h a - b) := by
    constructor
    · intro a
      rw [Int.cast_sub,lift,sub_eq_add_neg]
      rfl
    · intro i
      rw [cut]
      have nz : (p i.succ - p i.castSucc).val ≠ 0 := by
        rw [ne_eq,ZMod.val_eq_zero,sub_eq_zero,p.injective.eq_iff]
        exact ne_of_gt Fin.castSucc_lt_succ
      have := (p i.succ - p i.castSucc).val_lt
      dsimp [d]
      omega
    · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hb).trans (add_comm _ _))
  refine ⟨⟨q,_,g⟩,?_⟩
  ext a : 1
  rw [edge]
  change p (cycleOf p a) + -(b : Slot n) = p a + -(b : Slot n) + 1
  rw [(edge p a _).mp rfl]
  abel

/-- Game amplitudes are the cyclic first differences of the labels. -/
def label (p : Lay n) (j : Slot n) : ℤ := (p.symm j).val

def amp (p : Lay n) (j : Slot n) := label p j - label p (j-1)

lemma start_amp (hn : 1 ≤ n) : amp (straight n) = start n := by
  ext j
  change (j.val : ℤ) - ((j-1).val : ℤ) = if j = 0 then -(n : ℤ) else 1
  split_ifs with h
  · rw [h,zero_sub,ZMod.val_neg_one]
    simp
  have d : 0 < j.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp h)
  let : Fact (1 < n+1) := ⟨by omega⟩
  have u := ZMod.val_one (n+1)
  rw [ZMod.val_sub (u.le.trans d), u]
  omega

lemma recover {p q : Lay n} (e : amp p = amp q) : p = q := by
  let f := fun j => label p j - label q j
  have hf : ∀ j, f (j+1) = f j := by
    intro j
    have := congrFun e (j+1)
    rw [amp,amp,add_sub_cancel_right] at this
    dsimp [f]
    omega
  have zero : ∀ j, f j = 0 := by
    intro j
    have t : f j = f (p 0) := (constant_add f hf _).trans (constant_add f hf _).symm
    have u : f j = f (q 0) := (constant_add f hf _).trans (constant_add f hf _).symm
    simp only [f,label,symm_apply_apply,Fin.val_zero,Nat.cast_zero] at t u ⊢
    omega
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro j
  apply Fin.ext
  have h := sub_eq_zero.mp (zero j)
  unfold label at h
  exact_mod_cast h

lemma amp_at (p : Lay n) {x y : Lab n} (e : p y = p x+1) :
    amp p (p y) = (y.val : ℤ) - x.val := by
  simp only [amp,label,symm_apply_apply,show p y-1=p x by rw [e,add_sub_cancel_right]]

def exchange (p : Lay n) (x y : Lab n) : Lay n := (swap x y).trans p

lemma amp_exchange (p : Lay n) (x y : Lab n) (e : p y = p x+1) (ne : x ≠ y) :
    amp (exchange p x y) = fire n (p y) (amp p) := by
  have H (j : Slot n) : label (exchange p x y) j =
      label p j + ((if j = p x then 1 else 0) - (if j = p y then 1 else 0))*amp p (p y) := by
    rw [amp_at p e]
    change ((swap x y (p.symm j)).val : ℤ) = _
    by_cases h : j = p x
    · simp [h,label,ne]
    by_cases h' : j = p y
    · simp [h',label,Ne.symm ne]
    rw [swap_apply_of_ne_of_ne (mt (symm_apply_eq _).mp h) (mt (symm_apply_eq _).mp h'),
      if_neg h,if_neg h']
    simp [label]
  ext j
  rw [fire,cartan,amp,H,H]
  have z : p x = p y - 1 := by rw [e,add_sub_cancel_right]
  simp only [show (j-1=p x) ↔ j=p y by rw [sub_eq_iff_eq_add,e],
    show (j-1=p y) ↔ j=p y+1 from sub_eq_iff_eq_add]
  rw [z]
  unfold amp
  split_ifs <;> ring

def bump (h : Lab n → ℤ) (x y a : Lab n) :=
  h a + (if a=x then 1 else 0) - (if a=y then 1 else 0)

/-- A gap changes by at most one. A collision modulo n+1 excludes either endpoint. -/
lemma good_exchange {p : Lay n} {h : Lab n → ℤ} (g : Good p h) (x y : Lab n)
    (e : p y = p x+1) (sep : x.val+2 ≤ y.val ∨ y.val+2 ≤ x.val) :
    Good (exchange p x y) (bump h x y) := by
  have ne : x ≠ y := by intro hxy; subst y; omega
  have res : ∀ a, (bump h x y a : Slot n) = exchange p x y a := by
    intro a
    change _ = p (swap x y a)
    by_cases h1 : a = x
    · simp [bump,h1,g.cast,e,ne]
    by_cases h2 : a = y
    · simp [bump,h2,g.cast,e,Ne.symm ne]
    simp [bump,h1,h2,g.cast,swap_apply_of_ne_of_ne]
  refine ⟨res,?_,?_⟩
  · intro i
    let d := bump h x y i.succ - bump h x y i.castSucc
    have le : 0 ≤ d ∧ d ≤ (n:ℤ)+1 := by
      have := g.gap i
      have nxt : i.succ.val = i.castSucc.val + 1 := rfl
      unfold d bump
      split_ifs <;> subst_vars <;> omega
    have nz : (d : Slot n) ≠ 0 := by
      dsimp [d]
      rw [Int.cast_sub,res,res,sub_eq_zero,(exchange p x y).injective.eq_iff]
      exact ne_of_gt Fin.castSucc_lt_succ
    have low : d ≠ 0 := fun u => nz (by rw [u,Int.cast_zero])
    have high : d ≠ (n:ℤ)+1 := by
      intro u
      apply nz
      rw [u,← Nat.cast_succ,Int.cast_natCast,ZMod.natCast_self]
    change 0 < d ∧ d < (n:ℤ)+1
    omega
  · simp [bump,sum_add_distrib,sum_sub_distrib,g.total]

lemma energy {p : Lay n} {h : Lab n → ℤ} (g : Good p h) (x y : Lab n)
    (lt : x.val+2 ≤ y.val) :
    (∑ a, (bump h x y a)^2).toNat < (∑ a, (h a)^2).toNat := by
  have mono : StrictMono h := Fin.strictMono_iff_lt_succ.mpr fun i => sub_pos.mp (g.gap i).1
  let z : Lab n := ⟨x.val+1,by omega⟩
  have h1 := mono (show x < z from Nat.lt_succ_self _)
  have h2 := mono (show z < y from lt)
  have ins (a : Lab n) : (bump h x y a)^2 = (h a)^2 +
      (if a=x then 2*h x+1 else 0) + (if a=y then -2*h y+1 else 0) := by
    have ne : x ≠ y := by intro hxy; subst y; omega
    unfold bump
    split_ifs <;> subst_vars <;> first | contradiction | ring
  simp_rw [ins]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have pos : 0 ≤ ∑ a, (bump h x y a)^2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  simp_rw [ins] at pos
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at pos
  omega

/-- If no backward move is possible, the initial segment 0,1,... extends around the whole circle. -/
lemma ordered (hn : 1 ≤ n) {p : Lay n} {h : Lab n → ℤ} (g : Good p h)
    (none : ∀ x y, p y = p x+1 → y.val ≤ x.val+1) : p = straight n := by
  have B : ∀ a : Lab n, ∀ b : Lab n, b ≤ a → p b = p 0 + (b.val : Slot n) := by
    intro a
    induction a using Fin.induction with
    | zero =>
      intro b le
      rw [show b = 0 from le_antisymm le (Fin.zero_le _)]
      simp
    | succ i ih =>
      intro b le
      by_cases small : b ≤ i.castSucc
      · exact ih b small
      have nxt : i.succ.val = i.castSucc.val + 1 := rfl
      have bb : b = i.succ := by
        apply Fin.ext
        change b.val ≤ i.succ.val at le
        change ¬ b.val ≤ i.castSucc.val at small
        omega
      subst b
      let y := cycleOf p i.castSucc
      have e : p y = p i.castSucc+1 := (edge p _ _).mp rfl
      have l := none i.castSucc y e
      rw [ih _ le_rfl, add_assoc, ← Nat.cast_succ, Fin.val_castSucc] at e
      have eq : y = i.succ := by
        by_contra h'
        have c : y ≤ i.castSucc := by
          have neq : y.val ≠ i.succ.val := fun H => h' (Fin.ext H)
          change y.val ≤ i.castSucc.val
          omega
        rw [ih _ c,add_left_cancel_iff] at e
        have v := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt y.isLt,
          ZMod.val_natCast_of_lt (by omega : i.val+1 < n+1)] at v
        exact h' (Fin.ext v)
      rw [eq] at e
      exact e
  apply unique_positions g (base_good hn)
  intro i
  rw [B _ i.succ le_rfl, B _ i.castSucc le_rfl, add_sub_add_left_eq_sub]
  exact congrArg₂ (· - ·) (ZMod.natCast_zmod_val (straight n i.succ))
    (ZMod.natCast_zmod_val (straight n i.castSucc))

lemma forward (p : Lay n) (x y : Lab n) (e : p y = p x+1) (lt : y.val+2 ≤ x.val) :
    gameStep n (amp p) (amp (exchange p x y)) := by
  exact ⟨p y,by rw [amp_at p e];omega,
    amp_exchange p x y e (by intro eq; subst y;omega)⟩

lemma exchange_left (p : Lay n) (x y : Lab n) : exchange p x y x = p y := by
  change p (swap x y x) = _
  rw [swap_apply_left]

lemma exchange_right (p : Lay n) (x y : Lab n) : exchange p x y y = p x := by
  change p (swap x y y) = _
  rw [swap_apply_right]

lemma undo (p : Lay n) (x y : Lab n) : exchange (exchange p x y) y x = p := by
  apply Equiv.ext
  intro i
  change p (swap x y (swap y x i)) = p i
  rw [swap_comm y x, swap_apply_self]

/-- Sort by backward moves. The square sum is a nonnegative integer. -/
theorem reachable (hn : 1 ≤ n) (p : Lay n) (h : Lab n → ℤ) (g : Good p h) :
    ReflTransGen (gameStep n) (start n) (amp p) := by
  by_cases none : ∀ x y, p y = p x+1 → y.val ≤ x.val+1
  · rw [ordered hn g none,start_amp hn]
  push Not at none
  obtain ⟨x,y,e,lt⟩ := none
  have b := reachable hn _ _ (good_exchange g x y e (.inl lt))
  have a := forward (exchange p x y) y x (by rw [exchange_left,exchange_right,e]) lt
  rw [undo] at a
  exact b.tail a
termination_by (∑ a, (h a)^2).toNat
decreasing_by exact energy g x y lt

def asCycle (hn : 1 ≤ n) (w : Chosen n) : CircPerm n :=
  ⟨cycleOf w.val,cycle_ok hn w.val⟩

def asGame (hn : 1 ≤ n) (w : Chosen n) : Reach n :=
  ⟨amp w.val,by obtain ⟨h,g⟩ := w.property; exact reachable hn _ h g⟩

theorem cycleBij (hn : 1 ≤ n) : Function.Bijective (asCycle hn) := by
  constructor
  · exact fun a b e => same_cycle a b (congrArg Subtype.val e)
  · intro c
    obtain ⟨p,e⟩ := represent hn c
    obtain ⟨q,f⟩ := choose_rotation p
    exact ⟨q,Subtype.ext (f.trans e)⟩

lemma match_step (hn : 1 ≤ n) (w : Chosen n) (x y : Lab n)
    (e : w.val y = w.val x + 1) (lt : y.val+2 ≤ x.val) :
    ∃ v : Chosen n, v.val = exchange w.val x y ∧
      (asCycle hn v).val = swap y x * (asCycle hn w).val * swap y x := by
  obtain ⟨h,g⟩ := w.property
  refine ⟨⟨_,_,good_exchange g x y e (.inr lt)⟩,rfl,?_⟩
  change cycleOf ((swap x y).trans w.val) = swap y x * cycleOf w.val * swap y x
  rw [relabel,swap_comm y x]
  rfl

theorem play (hn : 1 ≤ n) (w v : Chosen n)
    (e : circStep n (asCycle hn w) (asCycle hn v)) :
    gameStep n (amp w.val) (amp v.val) := by
  obtain ⟨y,x,lt,xy,eq⟩ := e
  have h := (edge w.val x y).mp xy
  obtain ⟨u,r,s⟩ := match_step hn w x y h lt
  have vu : v = u := (cycleBij hn).1 (Subtype.ext (eq.trans s.symm))
  rw [vu,r]
  exact forward w.val x y h lt

theorem follow (hn : 1 ≤ n) (w : Chosen n) {a : Slot n → ℤ}
    (m : gameStep n (amp w.val) a) :
    ∃ v : Chosen n, amp v.val = a ∧ circStep n (asCycle hn w) (asCycle hn v) := by
  obtain ⟨i,lt,rfl⟩ := m
  let x := w.val.symm (i-1)
  let y := w.val.symm i
  have hx : w.val x = i-1 := w.val.apply_symm_apply _
  have hy : w.val y = i := w.val.apply_symm_apply _
  have e : w.val y = w.val x + 1 := by rw [hx,hy,sub_add_cancel]
  have gap : y.val + 2 ≤ x.val := by
    rw [← hy,amp_at w.val e] at lt
    omega
  obtain ⟨v,r,s⟩ := match_step hn w x y e gap
  refine ⟨v,?_,y,x,gap,(edge w.val x y).mpr e,s⟩
  rw [r,amp_exchange _ _ _ e (by intro eq; rw [eq] at gap; omega),hy]

theorem gameBij (hn : 1 ≤ n) : Function.Bijective (asGame hn) := by
  constructor
  · exact fun _ _ e => Subtype.ext (recover (congrArg Subtype.val e))
  · rintro ⟨a,ha⟩
    suffices ∃ w : Chosen n, amp w.val = a by
      obtain ⟨w,hw⟩ := this
      exact ⟨w,Subtype.ext hw⟩
    induction ha with
    | refl => exact ⟨⟨_,_,base_good hn⟩,start_amp hn⟩
    | tail _ m ih =>
      obtain ⟨w,rfl⟩ := ih
      obtain ⟨v,e,_⟩ := follow hn w m
      exact ⟨v,e⟩

/-- Transport finite paths in both directions. -/
lemma travel (hn : 1 ≤ n) (w v : Chosen n) :
    ReflTransGen (circStep n) (asCycle hn w) (asCycle hn v) ↔
      ReflTransGen (gameStep n) (amp w.val) (amp v.val) := by
  constructor
  · intro path
    let E := Equiv.ofBijective _ (cycleBij hn)
    let f := fun c => amp (E.symm c).val
    have H (a b) (ab : circStep n a b) : gameStep n (f a) (f b) := by
      apply play hn
      change circStep n (E (E.symm a)) (E (E.symm b))
      simpa using ab
    have G := ReflTransGen.lift f H _ _ path
    change ReflTransGen (gameStep n) (amp (E.symm (E w)).val) (amp (E.symm (E v)).val) at G
    simpa using G
  · intro path
    have back (a) (ha : ReflTransGen (gameStep n) (amp w.val) a) :
        ∃ u : Chosen n, amp u.val = a ∧ ReflTransGen (circStep n) (asCycle hn w) (asCycle hn u) := by
      induction ha with
      | refl => exact ⟨w,rfl,.refl⟩
      | tail _ step ih =>
        obtain ⟨u,rfl,hu⟩ := ih
        obtain ⟨z,e,hz⟩ := follow hn u step
        exact ⟨z,e,hu.tail hz⟩
    obtain ⟨u,e,g⟩ := back _ path
    have uv : u = v := Subtype.ext (recover e)
    exact uv ▸ g

theorem solve (hn : 1 ≤ n) :
    ∃ f : CircPerm n ≃ Reach n, ∀ σ τ : CircPerm n,
      ReflTransGen (circStep n) σ τ ↔
        ReflTransGen (gameStep n) (f σ).1 (f τ).1 := by
  let c := Equiv.ofBijective _ (cycleBij hn)
  let a := Equiv.ofBijective _ (gameBij hn)
  refine ⟨c.symm.trans a,fun x y => ?_⟩
  have t := travel hn (c.symm x) (c.symm y)
  change ReflTransGen (circStep n) (c (c.symm x)) (c (c.symm y)) ↔ _ at t
  rw [apply_symm_apply,apply_symm_apply] at t
  exact t

end CycleGame

theorem OMA.solution : type_of% @OMA.S_circular_numbers_game_isomorphism.main := by
  exact fun n hn => CycleGame.solve hn
