import OMAStatements.S_mo_18338
import Mathlib

-- Problem: mo-18338
-- Upstream: https://mathoverflow.net/questions/18338
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_18338
open OMA.S_mo_18338

variable (S : OMA.S_mo_18338.Semiring) (G : FinGrp)

lemma cancel (H : Grp) (a b : H.Carrier) : H.mul (H.inv a) (H.mul a b) = b := by
  rw [← H.mul_assoc, H.inv_mul, H.one_mul]

lemma undo (H : Grp) (a b : H.Carrier) : H.mul a (H.mul (H.inv a) b) = b := by
  rw [← H.mul_assoc, H.mul_inv, H.one_mul]

def total {α : Type} (l : List α) (f : α → S.Carrier) := listSum S (l.map f)

lemma az (a : S.Carrier) : S.str.add a S.str.zero = a := by
  rw [S.str.add_comm, S.str.zero_add]

lemma perm {α : Type} {l k : List α} (p : l.Perm k) (f : α → S.Carrier) :
    total S l f = total S k f := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (S.str.add (f a)) ih
  | swap a b l =>
    change S.str.add (f b) (S.str.add (f a) _) = S.str.add (f a) (S.str.add (f b) _)
    rw [← S.str.add_assoc, S.str.add_comm (f b), S.str.add_assoc]
  | trans _ _ h k => exact h.trans k

lemma translate (a : G.Carrier) (f : G.Carrier → S.Carrier) :
    total S G.elems f = total S G.elems (fun b => f (G.mul a b)) := by
  have inj : Function.Injective (G.mul a) := by
    intro x y h
    simpa only [cancel] using congrArg (G.mul (G.inv a)) h
  have p := (List.perm_ext_iff_of_nodup G.nodup_elems (G.nodup_elems.map inj)).mpr
    (fun x => iff_of_true (G.mem_elems x)
      (List.mem_map.mpr ⟨_, G.mem_elems (G.mul (G.inv a) x), undo _ _ _⟩))
  simpa only [total, List.map_map, Function.comp_def] using perm S p f

variable {α : Type} (l : List α)

lemma zeroT : total S l (fun _ => S.str.zero) = S.str.zero := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (S.str.zero_add _).trans ih

lemma addT (f g : α → S.Carrier) :
    total S l (fun x => S.str.add (f x) (g x)) = S.str.add (total S l f) (total S l g) := by
  induction l with
  | nil => exact (S.str.zero_add _).symm
  | cons a l ih =>
    simp only [total, List.map_cons, listSum] at *
    rw [ih, S.str.add_assoc, ← S.str.add_assoc (g a), S.str.add_comm (g a),
      S.str.add_assoc, S.str.add_assoc]

lemma leftT (a : S.Carrier) (f : α → S.Carrier) :
    S.str.mul a (total S l f) = total S l (fun x => S.str.mul a (f x)) := by
  induction l with
  | nil => exact S.str.mul_zero _
  | cons x l ih => exact (S.str.left_distrib _ _ _).trans (congrArg (S.str.add _) ih)

lemma rightT (a : S.Carrier) (f : α → S.Carrier) :
    S.str.mul (total S l f) a = total S l (fun x => S.str.mul (f x) a) := by
  induction l with
  | nil => exact S.str.zero_mul _
  | cons x l ih => exact (S.str.right_distrib _ _ _).trans (congrArg (S.str.add _) ih)

lemma swapT (k : List α) (f : α → α → S.Carrier) :
    total S l (fun x => total S k (f x)) = total S k (fun y => total S l (fun x => f x y)) := by
  induction l with
  | nil => exact (zeroT S k).symm
  | cons a l ih =>
    exact (congrArg (S.str.add (total S k (f a))) ih).trans (addT S k (f a) _).symm

lemma single (d : l.Nodup) (a : α) (ha : a ∈ l) (f : α → S.Carrier)
    (h : ∀ b, b ≠ a → f b = S.str.zero) : total S l f = f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨hb,hd⟩ := List.nodup_cons.mp d
    change S.str.add (f b) (total S l f) = _
    by_cases e : b = a
    · subst b
      have z : total S l f = total S l (fun _ => S.str.zero) := by
        unfold total
        exact congrArg _ (List.map_congr_left fun x hx => h x (by rintro rfl; contradiction))
      rw [z, zeroT, az]
    · rw [h b e, S.str.zero_add, ih hd ((List.mem_cons.mp ha).resolve_left (Ne.symm e))]

lemma delta (x : G.Carrier) [Decidable (x = G.one)] :
    finDelta G S x = if x = G.one then S.str.one else S.str.zero := by
  unfold finDelta
  cases G.decEq x G.one with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

lemma assocC (f g h : G.Carrier → S.Carrier) :
    finConv G S (finConv G S f g) h = finConv G S f (finConv G S g h) := by
  funext x
  unfold finConv
  simp only [← total.eq_def, rightT, leftT]
  rw [swapT]
  apply congrArg (total S G.elems)
  funext a
  rw [translate S G a]
  apply congrArg (total S G.elems)
  funext b
  have e : G.mul (G.inv (G.mul a b)) x = G.mul (G.inv b) (G.mul (G.inv a) x) := by
    apply Eq.trans _ (cancel G.toGrp (G.mul a b) (G.mul (G.inv b) (G.mul (G.inv a) x)))
    rw [G.mul_assoc a b, undo, undo]
  rw [cancel, e, S.str.mul_assoc]

def convRing : SemiringOn (G.Carrier → S.Carrier) where
  zero := fun _ => S.str.zero
  add := fun f g x => S.str.add (f x) (g x)
  one := finDelta G S
  mul := finConv G S
  add_assoc := fun _ _ _ => funext fun _ => S.str.add_assoc _ _ _
  add_comm := fun _ _ => funext fun _ => S.str.add_comm _ _
  zero_add := fun _ => funext fun _ => S.str.zero_add _
  mul_assoc := assocC S G
  one_mul := by
    classical
    intro f
    funext x
    simp only [finConv, ← total.eq_def]
    rw [single S _ G.nodup_elems G.one (G.mem_elems _)]
    · have e := cancel G.toGrp G.one x
      rw [G.one_mul] at e
      simp [delta, e, S.str.one_mul]
    · intro b hb
      simp [delta, hb, S.str.zero_mul]
  mul_one := by
    classical
    intro f
    funext x
    simp only [finConv, ← total.eq_def]
    rw [single S _ G.nodup_elems x (G.mem_elems _)]
    · simp [delta, G.inv_mul, S.str.mul_one]
    · intro b hb
      have ne : G.mul (G.inv b) x ≠ G.one := by
        intro e
        have u := undo G.toGrp b x
        rw [e, G.mul_one] at u
        exact hb u
      simp [delta, ne, S.str.mul_zero]
  zero_mul := by
    intro f
    funext x
    simp only [finConv, S.str.zero_mul, ← total.eq_def, zeroT]
  mul_zero := by
    intro f
    funext x
    simp only [finConv, S.str.mul_zero, ← total.eq_def, zeroT]
  left_distrib := by
    intro f g h
    funext x
    simp only [finConv, S.str.left_distrib, ← total.eq_def, addT]
  right_distrib := by
    intro f g h
    funext x
    simp only [finConv, S.str.right_distrib, ← total.eq_def, addT]

lemma mass (H : Grp) (μ : LeftInvMeasure H S) (B : H.Carrier → Prop)
    (n : Nat) (g : Fin n → H.Carrier)
    (hd : ∀ i j, i ≠ j → ∀ x, ¬ (B (H.mul (H.inv (g i)) x) ∧ B (H.mul (H.inv (g j)) x))) :
    μ.meas (fun x => ∃ i, B (H.mul (H.inv (g i)) x)) = nsmul S n (μ.meas B) := by
  induction n with
  | zero => simpa [nsmul] using μ.meas_empty
  | succ n ih =>
    simp only [Fin.exists_fin_succ]
    rw [μ.meas_union_disj, μ.meas_left_inv, ih (fun i => g i.succ)
      (fun i j e => hd _ _ (by simpa using e)), S.str.add_comm]
    · rfl
    · rintro x ⟨h,i,k⟩
      exact hd 0 i.succ (Fin.succ_ne_zero i).symm x ⟨h,k⟩

lemma torsion (n : Nat) (s : (zmodSemiring n).Carrier) :
    nsmul (zmodSemiring n) (n+1) s = (zmodSemiring n).str.zero := by
  change Fin (n+1) at s
  have aux (k : Nat) : (show Fin (n+1) from nsmul (zmodSemiring n) k s).val =
      k * s.val % (n+1) := by
    induction k with
    | zero => simp [nsmul, zmodSemiring, zmodSemiringOn]
    | succ k ih =>
      change ((show Fin (n+1) from nsmul (zmodSemiring n) k s).val + s.val) % (n+1) = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  apply Fin.ext
  rw [aux, Nat.mul_mod_right]
  rfl

lemma integers (n : Nat) (μ : LeftInvMeasure intAddGrp (zmodSemiring n)) :
    μ.meas (fun _ => True) = (zmodSemiring n).str.zero := by
  let m : ℤ := ↑(n+1 : Nat)
  have hm : 0 < m := by unfold m; omega
  let B : intAddGrp.Carrier → Prop := fun (x : ℤ) => x % m = 0
  let g : Fin (n+1) → intAddGrp.Carrier := fun i => (i.val : ℤ)
  have eq (i : Fin (n+1)) (x : ℤ) :
      B (intAddGrp.mul (intAddGrp.inv (g i)) x) ↔ x % m = (i.val : ℤ) := by
    change (-(i.val : ℤ) + x) % m = 0 ↔ _
    have hi : (i.val : ℤ) % m = i.val := Int.emod_eq_of_lt (by omega) (by unfold m; omega)
    rw [add_comm, ← sub_eq_add_neg, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hi]
  have cover : (fun _ : intAddGrp.Carrier => True) =
      fun x => ∃ i, B (intAddGrp.mul (intAddGrp.inv (g i)) x) := by
    funext x
    change ℤ at x
    have lo := Int.emod_nonneg x hm.ne'
    have hi := Int.emod_lt_of_pos x hm
    apply propext
    exact iff_of_true trivial ⟨⟨(x % m).toNat, by unfold m at *; omega⟩,
      (eq _ x).mpr (by simp [lo])⟩
  rw [cover, mass, torsion]
  rintro i j h x ⟨a,b⟩
  apply h
  apply Fin.ext
  exact_mod_cast ((eq i x).mp a).symm.trans ((eq j x).mp b)

lemma mink (H : Grp) (X Y : H.Carrier → Prop) :
    boolConv H X Y = minkowskiProd H X Y := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,k⟩
    exact ⟨a,_,h,k,undo H a z⟩
  · rintro ⟨a,b,h,k,rfl⟩
    exact ⟨a,h,by rwa [cancel]⟩

def tropical : SemiringOn (Option Int) where
  zero := none
  add := tropAdd
  one := some 0
  mul := tropMul
  add_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropAdd, max_assoc]
  add_comm := by
    intro a b
    cases a <;> cases b <;> simp [tropAdd, max_comm]
  zero_add := by intro a; rfl
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMul, add_assoc]
  one_mul := by intro a; cases a <;> simp [tropMul]
  mul_one := by intro a; cases a <;> simp [tropMul]
  zero_mul := by intro a; rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMul,tropAdd]
  right_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMul,tropAdd]

lemma monoAdd {a b c d : Option Int} (h : tropLe a b) (k : tropLe c d) :
    tropLe (tropAdd a c) (tropAdd b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tropAdd,tropLe] at * <;> omega

lemma monoMul {a b c d : Option Int} (h : tropLe a b) (k : tropLe c d) :
    tropLe (tropMul a c) (tropMul b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [tropMul,tropLe] at *
  omega

lemma monoT (f g : α → Option Int) (h : ∀ x, tropLe (f x) (g x)) :
    tropLe (total ⟨_, tropical⟩ l f) (total ⟨_, tropical⟩ l g) := by
  induction l with
  | nil => exact True.intro
  | cons a l ih => exact monoAdd (h a) ih

end OMA.Aux_mo_18338
open OMA.S_mo_18338 OMA.Aux_mo_18338

theorem OMA.solution : type_of% @OMA.S_mo_18338.main := by
  refine ⟨fun G S => ⟨convRing S G, rfl, rfl, rfl, rfl⟩, ⟨?_, integers⟩,
    ⟨?_, ?_, ?_⟩, tropical, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro G S μ n ht A B g hd hc
    rw [show A = _ from funext fun x => propext (hc x), mass S G μ B n g hd, ht]
  · rintro G S a b ne ⟨μ,h⟩
    have e := μ.meas_union_disj (fun x => a = x) (fun x => b = x)
      (by rintro x ⟨rfl,rfl⟩; contradiction)
    rw [h _ ⟨a,Or.inl rfl⟩, h _ ⟨a,rfl⟩, h _ ⟨b,rfl⟩] at e
    refine ⟨e.symm, fun s => ?_⟩
    have k := S.str.left_distrib s S.str.one S.str.one
    rw [← e, S.str.mul_one] at k
    exact k.symm
  · intro G S h
    refine ⟨fun l => if l.isEmpty then S.str.zero else S.str.one, rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · intro A B
      cases A <;> cases B <;> simp [S.str.zero_add, az, h]
    · intro g A
      cases A <;> rfl
  · intro G X Y Z
    refine ⟨fun z => by rw [mink], ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      simp only [mink, minkowskiProd]
      constructor
      · rintro ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,rfl⟩
        exact ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,(G.mul_assoc _ _ _).symm⟩
      · rintro ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,rfl⟩
        exact ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,G.mul_assoc _ _ _⟩
    · intro z
      simp [mink, minkowskiProd, G.one_mul]
    · intro z
      simp [mink, minkowskiProd, G.mul_one]
    · intro z
      simp [boolConv]
    · intro I F z
      constructor
      · rintro ⟨a,ha,i,hi⟩
        exact ⟨i,a,ha,hi⟩
      · rintro ⟨i,a,ha,hi⟩
        exact ⟨a,ha,i,hi⟩
  · intro G f g h k hf hh x
    exact monoT G.elems (fun y => tropMul (f y) (h (G.mul (G.inv y) x)))
      (fun y => tropMul (g y) (k (G.mul (G.inv y) x))) (fun y => monoMul (hf y) (hh _))
