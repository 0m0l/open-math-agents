import OMAReductions.R_oeis_a401670_R1_H3_R1

/-!
Two-sheet covers of finite graphs and the parity of projected cycles.
We integrate a mod-two difference equation by marking one vertex of every cycle.
The sheet at that vertex also determines which way to orient a matching.

We use the alternating-walk separation, the construction from sheets and the
coordinate lemma in the parent reduction by @Deldor14 (PR #274081).
The positivity witness adapts torus_pos from the first reduction (PR #172834).
See also Csikvári and Imolay, Lemma 14, Electron. J. Combin. 27 (2020), P3.25.
-/

noncomputable section
namespace DoubleCover
open Equiv Finset
open scoped Classical
abbrev Bit := ZMod 2
variable {V : Type}

def pick (S : Set V) (h : S.Nonempty) := h.choose
lemma pick_mem (S : Set V) (h : S.Nonempty) : pick S h ∈ S := h.choose_spec
lemma pick_eq {S T : Set V} {h : S.Nonempty} {k : T.Nonempty} (e : S = T) :
    pick S h = pick T k := by subst T; rfl

def root (p : Perm V) (x : V) := pick {y | p.SameCycle x y} ⟨x,.rfl⟩
lemma root_mem (p : Perm V) (x : V) : p.SameCycle x (root p x) :=
  pick_mem {y | p.SameCycle x y} ⟨x,.rfl⟩
lemma root_eq {p : Perm V} {x y : V} (h : p.SameCycle x y) :
    root p x = root p y := by
  apply pick_eq
  exact Set.ext fun z => ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

variable [Fintype V]

def cyc (p : Perm V) (x : V) := univ.filter (p.SameCycle x)

lemma mem_cyc {p : Perm V} {x y : V} : y ∈ cyc p x ↔ p.SameCycle x y := by
  simp [cyc]

lemma rotate (p : Perm V) (x : V) (b : V → Bit) :
    ∑ y ∈ cyc p x, b (p y) = ∑ y ∈ cyc p x, b y := by
  apply sum_bij (fun y _ => p y)
  · intro y hy
    rwa [mem_cyc, Perm.sameCycle_apply_right, ← mem_cyc]
  · exact fun _ _ _ _ h => p.injective h
  · intro y hy
    refine ⟨p.symm y, ?_, p.apply_symm_apply _⟩
    rwa [mem_cyc, Perm.sameCycle_symm_apply_right, ← mem_cyc]
  · intros; rfl

/-- Adding the value at the chosen vertex removes the constants in the kernel. -/
def diff (p : Perm V) (b : V → Bit) (y : V) :=
  b (p y) - b y + if root p y = y then b y else 0

lemma sum_diff (p : Perm V) (b : V → Bit) (x : V) :
    ∑ y ∈ cyc p x, diff p b y = b (root p x) := by
  simp only [diff, sum_add_distrib, sum_sub_distrib, rotate, sub_self, zero_add]
  rw [sum_eq_single_of_mem (root p x) (mem_cyc.mpr (root_mem p x))]
  · rw [← root_eq (root_mem p x), if_pos rfl]
  · intro y hy ne
    rw [← root_eq (mem_cyc.mp hy), if_neg (Ne.symm ne)]

lemma diff_inj (p : Perm V) : Function.Injective (diff p) := by
  intro b c h
  have hr (x : V) : b (root p x) = c (root p x) := by
    rw [← sum_diff p b x, h, sum_diff]
  have step (y : V) : b (p y) - c (p y) = b y - c y := by
    have e := congrFun h y
    have aux : (if root p y = y then b y else 0) = (if root p y = y then c y else 0) := by
      split_ifs with h
      · simpa only [h] using hr y
      · rfl
    unfold diff at e
    rw [aux] at e
    linear_combination e
  funext x
  obtain ⟨k,hk⟩ := (root_mem p x).exists_nat_pow_eq
  have const (n : ℕ) : b ((p^n) x) - c ((p^n) x) = b x - c x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, step, ih]
  apply sub_eq_zero.mp
  rw [← const k,hk,hr,sub_self]

def crossed (S : V → V → Prop) (x y : V) : Bit := if S x y then 1 else 0
def EvenCycles (p : Perm V) (S : V → V → Prop) : Prop :=
  ∀ x, Even (Nat.card {y // p.SameCycle x y} +
    Nat.card {y // p.SameCycle x y ∧ S y (p y)})

lemma parity (p : Perm V) (S : V → V → Prop) :
    EvenCycles p S ↔ ∀ x, ∑ y ∈ cyc p x, (1 + crossed S y (p y)) = 0 := by
  apply forall_congr'
  intro x
  simp only [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, Nat.card_eq_fintype_card,
    Fintype.card_subtype, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, crossed,
    sum_boole, cyc, filter_filter]

lemma integrate (p : Perm V) (S : V → V → Prop) (h : EvenCycles p S) :
    ∃ b : V → Bit, (∀ x, b (root p x) = 0) ∧
      ∀ x, b (p x) = b x + (1 + crossed S x (p x)) := by
  obtain ⟨b,hb⟩ := (Finite.surjective_of_injective (diff_inj p)) (fun y => 1 + crossed S y (p y))
  have hr (x : V) : b (root p x) = 0 := by
    rw [← sum_diff p b x,hb]
    exact (parity p S).mp h x
  refine ⟨b,hr,fun x => ?_⟩
  have e := congrFun hb x
  have aux : (if root p x = x then b x else 0) = 0 := by
    split_ifs with hx
    · simpa only [hx] using hr x
    · rfl
  unfold diff at e
  rw [aux,add_zero] at e
  linear_combination e

omit [Fintype V] in
lemma integrate_unique (p : Perm V) (S : V → V → Prop) (b : V → Bit)
    (hr : ∀ x, b (root p x) = 0)
    (hs : ∀ x, b (p x) = b x + (1 + crossed S x (p x))) :
    diff p b = fun x => 1 + crossed S x (p x) := by
  funext x
  unfold diff
  rw [hs]
  split_ifs with hx
  · rw [show b x = 0 by simpa only [hx] using hr x]; simp
  · simp
end DoubleCover
end


/-! Choosing the forward orbit of an alternating walk. -/

noncomputable section
namespace DoubleCover
open Equiv
open scoped Classical
variable {V : Type}

lemma alt (u v : Bit) : u = v ∨ u = v + 1 := by revert u v; decide
lemma twice (u : Bit) : u + 1 + 1 = u := by revert u; decide

def flipB (V : Type) : Perm (V × Bit) where
  toFun x := (x.1,x.2+1)
  invFun x := (x.1,x.2+1)
  left_inv x := by simp [twice]
  right_inv x := by simp [twice]

lemma flip_sq (V : Type) : flipB V * flipB V = 1 := by
  ext x <;> simp [flipB,twice]

structure TwoWays (r : Perm (V × Bit)) : Prop where
  rev : ∀ {x y : V × Bit}, r.SameCycle x y →
    r.SameCycle (flipB V x) (flipB V y)
  sep : ∀ x, ¬r.SameCycle x (flipB V x)

def foot (r : Perm (V × Bit)) (x : V) : Set V :=
  {y | ∃ i j : Bit, r.SameCycle (x,i) (y,j)}

lemma foot_self (r : Perm (V × Bit)) (x : V) : x ∈ foot r x := ⟨0,0,.rfl⟩
def origin (r : Perm (V × Bit)) (x : V) := pick (foot r x) ⟨x,foot_self r x⟩

variable {r : Perm (V × Bit)}

lemma TwoWays.from_sheet (hr : TwoWays r) {x y : V} (h : y ∈ foot r x) (i : Bit) :
    ∃ j, r.SameCycle (x,i) (y,j) := by
  obtain ⟨u,v,h⟩ := h
  rcases alt i u with e|e <;> subst i
  · exact ⟨v,h⟩
  · exact ⟨v+1,hr.rev h⟩

lemma TwoWays.sheet (hr : TwoWays r) {x : V} {i j : Bit}
    (h : r.SameCycle (x,i) (x,j)) : i = j := by
  rcases alt j i with e|e
  · exact e.symm
  · subst j; exact (hr.sep (x,i) h).elim

lemma TwoWays.move (hr : TwoWays r) {x y : V} (h : y ∈ foot r x) :
    origin r x = origin r y := by
  apply pick_eq
  ext v
  obtain ⟨u,hu⟩ := hr.from_sheet h 0
  constructor
  · intro hv
    obtain ⟨b,hb⟩ := hr.from_sheet hv 0
    exact ⟨u,b,hu.symm.trans hb⟩
  · intro hv
    obtain ⟨b,hb⟩ := hr.from_sheet hv u
    exact ⟨0,b,hu.trans hb⟩

def Follows (r : Perm (V × Bit)) (p : Perm V) (b : V → Bit) :=
  ∀ x, r (x,b x) = (p x,b (p x))

variable [Fintype V]

lemma TwoWays.base_cycle (hr : TwoWays r) {p : Perm V} {b : V → Bit}
    (hl : Follows r p b) (x : V) : origin r x = root p x := by
  have act (n : ℕ) : (r^n) (x,b x) = ((p^n) x,b ((p^n) x)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' p,Perm.mul_apply,ih,hl,Perm.mul_apply]
  apply pick_eq
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := hr.from_sheet hy (b x)
    obtain ⟨n,hn⟩ := hi.exists_nat_pow_eq
    rw [act] at hn
    have e : (p^n) x = y := congrArg Prod.fst hn
    subst y
    exact Perm.sameCycle_pow_right.mpr (.rfl)
  · intro hy
    change p.SameCycle x y at hy
    obtain ⟨n,hn⟩ := hy.exists_nat_pow_eq
    subst y
    exact ⟨b x, b ((p^n) x), by
      rw [← act]
      exact Perm.sameCycle_pow_right.mpr (.rfl)⟩

lemma TwoWays.choose_dir (hr : TwoWays r) :
    ∃ (p : Perm V) (b : V → Bit), Follows r p b ∧ ∀ x, b (root p x) = 0 := by
  have mem (x : V) : origin r x ∈ foot r x := pick_mem (foot r x) _
  have sel (x : V) : ∃ i, r.SameCycle (x,i) (origin r x,0) := by
    obtain ⟨i,j,h⟩ := mem x
    rcases alt 0 j with hj|hj
    · exact ⟨i,by rw [hj]; exact h⟩
    · exact ⟨i+1,by rw [hj]; exact hr.rev h⟩
  choose b hb using sel
  let f (x : V) := (r (x,b x)).1
  have hf (x : V) : r (x,b x) = (f x,b (f x)) := by
    have h : r.SameCycle (x,b x) (r (x,b x)) := Perm.sameCycle_apply_right.mpr .rfl
    have eq := hr.move (x:=x) (y:=f x) ⟨_,_,h⟩
    have e := hb x
    rw [eq] at e
    exact Prod.ext rfl (hr.sheet ((h.symm.trans e).trans (hb (f x)).symm))
  have hi : Function.Injective f := by
    intro x y he
    have eq : r (x,b x) = r (y,b y) := by rw [hf,hf,he]
    exact congrArg Prod.fst (r.injective eq)
  let p := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have hl : Follows r p b := hf
  refine ⟨p,b,hl,fun x => ?_⟩
  rw [← hr.base_cycle hl x]
  have h := hb (origin r x)
  rw [← hr.move (mem x)] at h
  exact hr.sheet h

lemma TwoWays.unique_dir (hr : TwoWays r) {p q : Perm V} {b c : V → Bit}
    (hp : Follows r p b) (hb : ∀ x, b (root p x) = 0)
    (hq : Follows r q c) (hc : ∀ x, c (root q x) = 0) : p = q := by
  have at_origin {p : Perm V} {b : V → Bit} (hl : Follows r p b)
      (hz : ∀ x, b (root p x) = 0) (x : V) :
      r.SameCycle (x,b x) (origin r x,0) := by
    rw [hr.base_cycle hl, ← hz x]
    obtain ⟨n,hn⟩ := (root_mem p x).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply, ← hl, Perm.sameCycle_apply_right]
      exact ih
  ext x
  have e := hr.sheet ((at_origin hp hb x).trans (at_origin hq hc x).symm)
  exact congrArg Prod.fst (show (p x,b (p x)) = (q x,c (q x)) by rw [← hp, ← hq,e])

end DoubleCover
end


/-! The two finite sets are related by a matching with a normalized choice of sheets. -/

noncomputable section
namespace DoubleCover
open Equiv
open scoped Classical
variable {V : Type} {E S : V → V → Prop}

abbrev Dir (E S : V → V → Prop) :=
  {p : Perm V // (∀ x, E x (p x)) ∧ EvenCycles p S}

abbrev Mate (E S : V → V → Prop) :=
  {m : V × Bit → V × Bit // Function.Involutive m ∧
   ∀ z, E z.1 (m z).1 ∧ (m z).2 = z.2 + crossed S z.1 (m z).1}

def matePerm (m : Mate E S) : Perm (V × Bit) :=
  ⟨m.val,m.val,m.property.1,m.property.1⟩

def walk (m : Mate E S) := flipB V * matePerm m

def Link (p : Dir E S) (m : Mate E S) : Prop :=
  ∃ b : V → Bit, Follows (walk m) p.val b ∧ ∀ x, b (root p.val x) = 0

lemma forward {m : Mate E S} {p : Perm V} {b : V → Bit}
    (h : Follows (walk m) p b) (x : V) :
    m.val (x,b x) = (p x,b (p x)+1) := by
  have e := congrArg (flipB V) (h x)
  change (flipB V * flipB V) (m.val (x,b x)) = _ at e
  rw [flip_sq] at e
  exact e

lemma backward {m : Mate E S} {p : Perm V} {b : V → Bit}
    (h : Follows (walk m) p b) (x : V) :
    m.val (x,b x+1) = (p.symm x,b (p.symm x)) := by
  have e := forward h (p.symm x)
  rw [p.apply_symm_apply] at e
  rw [← e,m.property.1]

lemma sheet_step {m : Mate E S} {p : Perm V} {b : V → Bit}
    (h : Follows (walk m) p b) (x : V) :
    b (p x) = b x + (1 + crossed S x (p x)) := by
  have e := (m.property.2 (x,b x)).2
  rw [forward h] at e
  change b (p x)+1 = b x + crossed S x (p x) at e
  rw [← twice (b (p x)),e]
  abel

variable [Fintype V]

lemma two_ways (he : ∀ x, ¬E x x) (m : Mate E S) : TwoWays (walk m) := by
  have mm : matePerm m * matePerm m = 1 := Equiv.ext m.property.1
  have af (x : V × Bit) : flipB V x ≠ x := by
    intro eq
    have h : x.2 + 1 = x.2 := congrArg Prod.snd eq
    exact (by decide : (1:Bit) ≠ 0) (add_left_cancel (a := x.2) (by rwa [add_zero]))
  have mf (x : V × Bit) : matePerm m x ≠ x := by
    intro eq
    change m.val x = x at eq
    have h := (m.property.2 x).1
    rw [eq] at h
    exact he _ h
  refine ⟨?_, KingSeams.separate_reverse _ _ (flip_sq V) mm af mf⟩
  intro x y h
  have r := Perm.SameCycle.conj (g := flipB V) h
  have hm := inv_eq_of_mul_eq_one_left mm
  have eq : flipB V * walk m * (flipB V)⁻¹ = (walk m)⁻¹ := by
    rw [walk, ← mul_assoc,flip_sq,one_mul,mul_inv_rev,hm]
  rw [eq] at r
  exact r.of_inv

lemma exists_mate (he : ∀ x, ¬E x x) (sym : ∀ x y, E x y → E y x)
    (ss : ∀ x y, S x y ↔ S y x) (p : Dir E S) : ∃ m : Mate E S, Link p m := by
  obtain ⟨b,hb,hs⟩ := integrate p.val S p.property.2
  have hn (x : V) : p.val x ≠ x := by
    intro h
    have ht := p.property.1 x
    rw [h] at ht
    exact he x ht
  have hc (x y : V) : crossed S x y = crossed S y x := by
    simp only [crossed,ss x y]
  obtain ⟨M,hi,_,hM,hf,hr⟩ :=
    KingSeams.matching_of_sheets p.val b (crossed S) hc hs hn
  have good (z : V × Bit) : E z.1 (M z).1 := by
    obtain ⟨x,i⟩ := z
    rcases alt i (b x) with e|e <;> subst i
    · rw [hf]; exact p.property.1 x
    · rw [hr]
      have h := p.property.1 (p.val.symm x)
      rw [p.val.apply_symm_apply] at h
      exact sym _ _ h
  let m : Mate E S := ⟨M,hi,fun z => ⟨good z,hM z⟩⟩
  refine ⟨m,b,?_,hb⟩
  intro x
  change flipB V (M (x,b x)) = _
  rw [hf]
  exact Prod.ext rfl (twice _)

lemma exists_dir (he : ∀ x, ¬E x x) (m : Mate E S) : ∃ p : Dir E S, Link p m := by
  obtain ⟨p,b,hf,hb⟩ := (two_ways he m).choose_dir
  have good (x) : E x (p x) := by
    have h := (m.property.2 (x,b x)).1
    rw [forward hf] at h
    exact h
  have even : EvenCycles p S := by
    apply (parity p S).mpr
    intro x
    have e := sum_diff p b x
    rw [integrate_unique p S b hb (sheet_step hf),hb] at e
    exact e
  exact ⟨⟨p,good,even⟩,b,hf,hb⟩

lemma unique_mate {m n : Mate E S} {p : Dir E S} (h : Link p m) (k : Link p n) : m = n := by
  obtain ⟨b,hb,zb⟩ := h
  obtain ⟨c,hc,zc⟩ := k
  have e : b = c := diff_inj p.val ((integrate_unique _ S _ zb (sheet_step hb)).trans
    (integrate_unique _ S _ zc (sheet_step hc)).symm)
  subst c
  apply Subtype.ext
  funext ⟨x,i⟩
  rcases alt i (b x) with e|e <;> subst i
  · rw [forward hb,forward hc]
  · rw [backward hb,backward hc]

theorem cardinal (E S : V → V → Prop) (he : ∀ x, ¬E x x)
    (sym : ∀ x y, E x y → E y x) (ss : ∀ x y, S x y ↔ S y x) :
    Nat.card (Dir E S) = Nat.card (Mate E S) := by
  choose f hf using exists_mate he sym ss
  have hi : Function.Injective f := by
    intro p q eq
    obtain ⟨b,hb,zb⟩ := hf p
    obtain ⟨c,hc,zc⟩ := hf q
    rw [eq] at hb
    exact Subtype.ext ((two_ways he (f q)).unique_dir hb zb hc zc)
  have hs : Function.Surjective f := by
    intro m
    obtain ⟨p,hp⟩ := exists_dir he m
    exact ⟨p,unique_mate (hf p) hp⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

end DoubleCover
end


/-! Transporting matchings, and the two independent copies when no edge twists. -/

noncomputable section
namespace DoubleCover
open Equiv
open scoped Classical
variable {V W : Type} {E : V → V → Prop} {D : W → W → Prop}

abbrev Tiling (E : V → V → Prop) :=
  {m : V → V // Function.Involutive m ∧ ∀ x, E x (m x)}

def transport (e : V ≃ W) (h : ∀ x y, E x y ↔ D (e x) (e y))
    (m : Tiling E) : Tiling D :=
  ⟨fun z => e (m.val (e.symm z)), by
    intro z
    simp [m.property.1 _], by
    intro z
    simpa using (h _ _).mp (m.property.2 (e.symm z))⟩

lemma transport_card (e : V ≃ W) (h : ∀ x y, E x y ↔ D (e x) (e y)) :
    Nat.card (Tiling E) = Nat.card (Tiling D) := by
  have k : ∀ x y, D x y ↔ E (e.symm x) (e.symm y) := fun x y => by
    simpa using (h (e.symm x) (e.symm y)).symm
  apply Nat.card_congr
  exact ⟨transport e h,transport e.symm k,
    by intro m; apply Subtype.ext; funext x; simp [transport],
    by intro m; apply Subtype.ext; funext x; simp [transport]⟩

def sameLayer (V : Type) (_ _ : V) : Prop := False

lemma layer_eq (m : Mate E (sameLayer V)) (x : V) (i : Bit) : (m.val (x,i)).2 = i := by
  simpa [crossed,sameLayer] using (m.property.2 (x,i)).2

def separate (m : Mate E (sameLayer V)) (i : Bit) : Tiling E :=
  ⟨fun x => (m.val (x,i)).1, by
    intro x
    have e : ((m.val (x,i)).1,i) = m.val (x,i) := Prod.ext rfl (layer_eq m x i).symm
    change (m.val ((m.val (x,i)).1,i)).1 = x
    rw [e,m.property.1],
    fun x => (m.property.2 (x,i)).1⟩

def combine (f : Bit → Tiling E) : Mate E (sameLayer V) :=
  ⟨fun z => ((f z.2).val z.1,z.2), by
    rintro ⟨x,i⟩
    exact Prod.ext ((f i).property.1 x) rfl, by
    intro z
    exact ⟨(f z.2).property.2 _, by simp [crossed,sameLayer]⟩⟩

lemma same_card (E : V → V → Prop) :
    Nat.card (Mate E (sameLayer V)) = Nat.card (Tiling E) ^ 2 := by
  let e : Mate E (sameLayer V) ≃ (Bit → Tiling E) :=
    ⟨separate,combine,by
      intro m
      apply Subtype.ext
      funext ⟨x,i⟩
      exact Prod.ext rfl (layer_eq m x i).symm, by
      intro f
      funext i
      exact Subtype.ext rfl⟩
  rw [Nat.card_congr e,Nat.card_fun,show Nat.card Bit = 2 by simp [Bit]]

def cover (E S : V → V → Prop) (x y : V × Bit) :=
  E x.1 y.1 ∧ y.2 = x.2 + crossed S x.1 y.1

theorem cover_card {S : V → V → Prop} (e : (V × Bit) ≃ W)
    (h : ∀ x y, cover E S x y ↔ D (e x) (e y)) :
    Nat.card (Mate E S) = Nat.card (Tiling D) := transport_card e h

end DoubleCover
end


/-! Doubling the circumference of one coordinate. -/

noncomputable section
namespace DoubleCover
open Equiv OMA.S_oeis_a401670
open scoped Classical
abbrev Axis (n : ℕ) := Fin (2*n)
abbrev Board (w n : ℕ) := Axis w × Axis n
variable {w n : ℕ}

def join (x : Axis n) (i : Bit) : Axis (2*n) :=
  ⟨x.val + (if decide (i = 1) then 2*n else 0),by split <;> omega⟩

lemma join_iff (x y : Axis n) (i j : Bit) :
    join x i = join y j ↔ x = y ∧ i = j := by
  rcases alt i 0 with hi|hi <;> rcases alt j 0 with hj|hj <;>
    subst i <;> subst j <;> simp [Fin.ext_iff,join] <;> omega

lemma join_onto (x : Axis (2*n)) : ∃ (y : Axis n) (i : Bit), join y i = x := by
  by_cases h : x.val < 2*n
  · exact ⟨⟨x.val,h⟩,0,by simp [join]⟩
  · refine ⟨⟨x.val - 2*n,by omega⟩,1,?_⟩
    apply Fin.ext
    simp [join,Nat.sub_add_cancel (le_of_not_gt h)]

def seam (x y : Axis n) := Nat.dist x.val y.val + 1 = 2*n
lemma seam_sym (x y : Axis n) : seam x y ↔ seam y x := by
  unfold seam
  rw [Nat.dist_comm]

lemma join_near (hn : 2 ≤ n) (x y : Axis n) (i j : Bit) :
    Near true (2*n) (join x i) (join y j) ↔
      Near true n x y ∧ j = i + crossed seam x y := by
  have t := KingSeams.coordinate_cover n hn x y (decide (i = 1)) (decide (j = 1))
  refine t.trans (and_congr_right fun _ => ?_)
  change ((decide (i = 1) ≠ decide (j = 1)) ↔ seam x y) ↔ j = i + crossed seam x y
  clear t
  by_cases h : seam x y
  · simp only [crossed, h, iff_true]
    revert i j
    decide
  · simp only [crossed, h, iff_false]
    revert i j
    decide

def edge (w n : ℕ) (x y : Board w n) :=
  y ≠ x ∧ Near true w x.1 y.1 ∧ Near true n x.2 y.2
lemma edge_ir (x : Board w n) : ¬edge w n x x := fun h => h.1 rfl
lemma edge_sym (x y : Board w n) (h : edge w n x y) : edge w n y x := by
  exact ⟨Ne.symm h.1,by simpa [Near,Nat.dist_comm] using h.2.1,
    by simpa [Near,Nat.dist_comm] using h.2.2⟩

def horizontal (x y : Board w n) := seam x.1 y.1
def vertical (x y : Board w n) := seam x.2 y.2

def across (w n : ℕ) : (Board w n × Bit) ≃ Board (2*w) n :=
  Equiv.ofBijective (fun z => (join z.1.1 z.2,z.1.2)) (by
    constructor
    · rintro ⟨⟨x,y⟩,i⟩ ⟨⟨u,v⟩,j⟩ h
      simp only [Prod.mk.injEq,join_iff] at h
      exact Prod.ext (Prod.ext h.1.1 h.2) h.1.2
    · rintro ⟨x,y⟩
      obtain ⟨u,i,hi⟩ := join_onto x
      exact ⟨((u,y),i),Prod.ext hi rfl⟩)

def up (w n : ℕ) : (Board w n × Bit) ≃ Board w (2*n) :=
  Equiv.ofBijective (fun z => (z.1.1,join z.1.2 z.2)) (by
    constructor
    · rintro ⟨⟨x,y⟩,i⟩ ⟨⟨u,v⟩,j⟩ h
      simp only [Prod.mk.injEq,join_iff] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
    · rintro ⟨x,y⟩
      obtain ⟨v,i,hi⟩ := join_onto y
      exact ⟨((x,v),i),Prod.ext rfl hi⟩)

lemma across_edge (hw : 2 ≤ w) (a b : Board w n × Bit) :
    cover (edge w n) horizontal a b ↔ edge (2*w) n (across w n a) (across w n b) := by
  change _ ↔ across w n b ≠ across w n a ∧
    Near true (2*w) (join a.1.1 a.2) (join b.1.1 b.2) ∧ Near true n a.1.2 b.1.2
  rw [join_near hw, (across w n).injective.ne_iff]
  change ((b.1 ≠ a.1 ∧ _ ∧ _) ∧ b.2 = a.2 + crossed seam a.1.1 b.1.1) ↔ _
  constructor
  · rintro ⟨⟨h,hx,hy⟩,he⟩
    exact ⟨fun e => h (congrArg Prod.fst e),⟨hx,he⟩,hy⟩
  · rintro ⟨ne,⟨hx,he⟩,hy⟩
    refine ⟨⟨fun h => ne (Prod.ext h ?_),hx,hy⟩,he⟩
    have ns : ¬ seam a.1.1 a.1.1 := by simp [seam]; omega
    simpa [h,crossed,ns] using he

lemma up_edge (hn : 2 ≤ n) (a b : Board w n × Bit) :
    cover (edge w n) vertical a b ↔ edge w (2*n) (up w n a) (up w n b) := by
  change _ ↔ up w n b ≠ up w n a ∧
    Near true w a.1.1 b.1.1 ∧ Near true (2*n) (join a.1.2 a.2) (join b.1.2 b.2)
  rw [join_near hn, (up w n).injective.ne_iff]
  change ((b.1 ≠ a.1 ∧ _ ∧ _) ∧ b.2 = a.2 + crossed seam a.1.2 b.1.2) ↔ _
  constructor
  · rintro ⟨⟨h,hx,hy⟩,he⟩
    exact ⟨fun e => h (congrArg Prod.fst e),hx,hy,he⟩
  · rintro ⟨ne,hx,hy,he⟩
    refine ⟨⟨fun h => ne (Prod.ext h ?_),hx,hy⟩,he⟩
    have ns : ¬ seam a.1.2 a.1.2 := by simp [seam]; omega
    simpa [h,crossed,ns] using he

end DoubleCover
end


/-! The two successive doublings of the king graph. -/
noncomputable section
namespace DoubleCover
open Equiv OMA.S_oeis_a401670
open scoped Classical

def plain (w n : ℕ) := Nat.card {p : Perm (Board w n) //
   (∀ x, edge w n x (p x)) ∧ ∀ x, Even (Nat.card {y // p.SameCycle x y})}

lemma plain_eq (w n : ℕ) :
    plain w n = Nat.card (Tiling (edge w n)) ^ 2 := by
  have eq : plain w n = Nat.card (Dir (edge w n) (sameLayer _)) := by
    simp [plain,Dir,EvenCycles,sameLayer]
  exact eq.trans ((cardinal _ _ edge_ir edge_sym (fun _ _ => Iff.rfl)).trans (same_card _))

lemma count_across (w n : ℕ) (hw : 2 ≤ w) :
    Nat.card (Dir (edge w n) horizontal) = Nat.card (Tiling (edge (2*w) n)) :=
  (cardinal _ _ edge_ir edge_sym (fun x y => seam_sym x.1 y.1)).trans
    (cover_card (across w n) (across_edge hw))

lemma count_up (w n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Dir (edge w n) vertical) = Nat.card (Tiling (edge w (2*n))) :=
  (cardinal _ _ edge_ir edge_sym (fun x y => seam_sym x.2 y.2)).trans
    (cover_card (up w n) (up_edge hn))

lemma square_eq (n : ℕ) :
    Nat.card (Tiling (edge n n)) = tilingCount true n := by
  let D (x y : Board n n) := y ≠ x ∧ Near true n y.1 x.1 ∧ Near true n y.2 x.2
  change _ = Nat.card (Tiling D)
  apply transport_card (Equiv.refl _)
  intro x y
  simp [D,edge,Near,Nat.dist_comm]

/-- The adjacent-row matching from the parent reduction's torus_pos works
at every width, including the intervening rectangle. -/
lemma positive (w n : ℕ) : 0 < Nat.card (Tiling (edge w n)) := by
  let flip (i : Fin (2*n)) : Fin (2*n) :=
    ⟨if i.val % 2 = 0 then i.val+1 else i.val-1, by split <;> omega⟩
  have invFlip (i : Fin (2*n)) : flip (flip i) = i := by
    apply Fin.ext
    simp only [flip]
    split_ifs <;> omega
  have neFlip (i : Fin (2*n)) : flip i ≠ i := by
    intro h
    have h' := congrArg Fin.val h
    simp only [flip] at h'
    split_ifs at h' <;> omega
  have distFlip (i : Fin (2*n)) : Nat.dist i.val (flip i).val ≤ 1 := by
    simp only [flip, Nat.dist]
    split_ifs <;> omega
  let m : Board w n → Board w n := fun p => (p.1, flip p.2)
  have valid : ∀ p, edge w n p (m p) := by
    rintro ⟨x,y⟩
    simp [edge,m,Near,neFlip,distFlip]
  have inv : Function.Involutive m := by rintro ⟨x,y⟩; simp [m,invFlip]
  exact Nat.card_pos_iff.2 ⟨⟨⟨m, inv, valid⟩⟩, inferInstance⟩
end DoubleCover
end

open DoubleCover OMA.S_oeis_a401670 in
theorem OMA.solution : OMA.R_oeis_a401670_R1_H3_R1.H1 := by
  intro n hn
  change plain n n = (tilingCount true n)^2 ∧
    0 < Nat.card (Dir (edge n n) horizontal) ∧
    plain (2*n) n = Nat.card (Dir (edge n n) horizontal)^2 ∧
    Nat.card (Dir (edge (2*n) n) vertical) = tilingCount true (2*n)
  rw [count_across _ _ hn,count_up _ _ hn,plain_eq,plain_eq,square_eq,square_eq]
  exact ⟨rfl,positive _ _,rfl,rfl⟩
