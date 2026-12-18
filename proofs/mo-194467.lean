import OMAStatements.S_mo_194467

-- Problem: mo-194467 (statement written in this run, statements/mo-194467.lean)
-- Credit: @julianibarz

namespace OMA.Mo194467

open scoped BigOperators
open Finset Classical

private noncomputable def tally {E : Type*} [Fintype E] (P : E → Prop) : ℕ :=
  ∑ e : E, if P e then 1 else 0

private theorem tally_eq_card {E : Type*} [Fintype E] (P : E → Prop) :
    tally P = Nat.card {e : E // P e} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.sum_boole P _

private theorem tally_congr {E : Type*} [Fintype E] {P Q : E → Prop}
    (h : ∀ e, P e ↔ Q e) : tally P = tally Q := by
  unfold tally
  exact Finset.sum_congr rfl (fun e _ => if_congr (h e) rfl rfl)

private theorem tally_equiv {E F : Type*} [Fintype E] [Fintype F] (g : E ≃ F)
    {P : E → Prop} {Q : F → Prop} (h : ∀ e, P e ↔ Q (g e)) : tally P = tally Q := by
  rw [tally_eq_card, tally_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquiv g h)

private theorem tally_mono {E : Type*} [Fintype E] {P Q : E → Prop}
    (h : ∀ e, P e → Q e) : tally P ≤ tally Q := by
  unfold tally
  exact Finset.sum_le_sum (fun e _ => by by_cases hp : P e <;> simp_all)

private theorem tally_or {E : Type*} [Fintype E] {P Q : E → Prop}
    (h : ∀ e, ¬(P e ∧ Q e)) :
    tally (fun e => P e ∨ Q e) = tally P + tally Q := by
  unfold tally
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  specialize h e
  by_cases hp : P e <;> by_cases hq : Q e <;> simp_all

private theorem tally_pair {A B : Type*} [Fintype A] [Fintype B] (P : A × B → Prop) :
    tally P = ∑ a : A, tally (fun b : B => P (a,b)) := by
  unfold tally
  exact Fintype.sum_prod_type _

private theorem tally_constant {A : Type*} [Fintype A] (P : Prop) :
    tally (fun _ : A => P) = if P then Fintype.card A else 0 := by
  by_cases h : P <;> simp [tally, h]

private theorem tally_fiber {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B)
    (P : A → Prop) :
    tally (fun a => f a = b ∧ P a) =
      tally (fun a : {a : A // f a = b} => P a.1) := by
  rw [tally_eq_card, tally_eq_card]
  exact Nat.card_congr
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      invFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem tally_group {A I : Type*} [Fintype A] [Fintype I] (f : A → I)
    (P : A → Prop) :
    tally P = ∑ i : I, tally (fun a : {a : A // f a = i} => P a.1) := by
  unfold tally
  rw [← (Equiv.sigmaFiberEquiv f).sum_comp]
  exact Fintype.sum_sigma _

private theorem tally_regular {A I : Type*} [Fintype A] [Fintype I]
    (f : A → I) (P : I → Prop) (p : ℕ)
    (hf : ∀ i, Nat.card {a : A // f a = i} = p) :
    tally (fun a => P (f a)) = p * tally P := by
  rw [tally_group f]
  unfold tally
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : Fintype.card {a : A // f a = i} = p := Nat.card_eq_fintype_card.symm.trans (hf i)
  have he : ∀ a : {a : A // f a = i}, P (f a.1) ↔ P i := by intro a; rw [a.2]
  calc
    (∑ a : {a : A // f a = i}, if P (f a.1) then 1 else 0) =
        ∑ _ : {a : A // f a = i}, if P i then 1 else 0 :=
      Finset.sum_congr rfl (fun a _ => if_congr (he a) rfl rfl)
    _ = _ := by simp [hc, mul_ite]

private theorem tally_fin_lt {m u : ℕ} (h : u ≤ m) :
    tally (fun y : Fin m => y.val < u) = u := by
  rw [tally_eq_card]
  let e : {y : Fin m // y.val < u} ≃ Fin u :=
    { toFun := fun y => ⟨y.1.val, y.2⟩
      invFun := fun y => ⟨⟨y.val, y.isLt.trans_le h⟩, y.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [Nat.card_fin] using Nat.card_congr e

private theorem tally_zmod_lt {m u : ℕ} [NeZero m] (h : u ≤ m) :
    tally (fun y : ZMod m => y.val < u) = u := by
  rw [tally_eq_card]
  let e : {y : ZMod m // y.val < u} ≃ Fin u :=
    { toFun := fun y => ⟨y.1.val,y.2⟩
      invFun := fun y => ⟨(y.val : ZMod m), by rw [ZMod.val_natCast_of_lt (y.isLt.trans_le h)]; exact y.isLt⟩
      left_inv := fun y => Subtype.ext (ZMod.natCast_zmod_val y.1)
      right_inv := fun y => Fin.ext (ZMod.val_natCast_of_lt (y.isLt.trans_le h)) }
  simpa [Nat.card_fin] using Nat.card_congr e

private theorem tally_eq {A : Type*} [Fintype A] (a : A) :
    tally (fun b : A => b = a) = 1 := by
  rw [tally_eq_card]
  let e : {b : A // b = a} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨a,rfl⟩
      left_inv := fun b => Subtype.ext b.2.symm
      right_inv := fun _ => rfl }
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr e

private theorem tally_subset {A : Type*} [Fintype A] (s : Finset A) :
    tally (fun a : A => a ∈ s) = s.card := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using tally_eq_card (fun a => a ∈ s)

/- Pigeonhole the simultaneous degree profiles. Equal fibers of the marginal maps
allow each coordinate family to inherit the bound from the same joint fiber. -/

private theorem sum_card_fibers {A B : Type*} [Fintype A] [Fintype B] (f : A → B) :
    Fintype.card A = ∑ y : B, Nat.card {x : A // f x = y} := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun y _ => Nat.card_eq_fintype_card.symm

private theorem card_fibers_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B) (g : B → C) (z : C) (v : ℕ)
    (h : ∀ b, Nat.card {a : A // f a = b} = v) :
    Nat.card {a : A // g (f a) = z} = Nat.card {b : B // g b = z} * v := by
  let u : {a : A // g (f a) = z} → {b : B // g b = z} := fun a => ⟨f a.1, a.2⟩
  rw [Nat.card_eq_fintype_card (α := {a : A // g (f a) = z}), sum_card_fibers u]
  have hh (b : {b : B // g b = z}) :
      Nat.card {a : {a : A // g (f a) = z} // u a = b} = v := by
    let e : {a : {a : A // g (f a) = z} // u a = b} ≃ {a : A // f a = b.1} :=
      { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩
        invFun := fun a => ⟨⟨a.1, by rw [a.2]; exact b.2⟩, Subtype.ext a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, h]
  simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [Nat.card_eq_fintype_card]

private theorem choose_profile {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype I] [DecidableEq I] [Nonempty A] (f : I → A → B) (g : B → C)
    (h : ∀ i x y, Nat.card {p : A // f i p = x} = Nat.card {p : A // f i p = y}) :
    ∃ p : A, ∀ i, Fintype.card B ≤ Fintype.card (I → C) *
      Nat.card {x : B // g x = g (f i p)} := by
  let joint : A → I → C := fun p i => g (f i p)
  let size (q : I → C) := Nat.card {p : A // joint p = q}
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (Finset.univ : Finset (I → C))
    size ⟨joint (Classical.choice ‹Nonempty A›), Finset.mem_univ _⟩
  have hsum : Fintype.card A ≤ Fintype.card (I → C) * size q := by
    rw [sum_card_fibers joint]
    change (∑ q' : I → C, size q') ≤ _
    calc
      _ ≤ ∑ _ : I → C, size q := Finset.sum_le_sum (fun q' h => hq q' h)
      _ = _ := by simp
  have hpos : 0 < size q := by
    by_contra! hz
    have := Fintype.card_pos (α := A)
    have : size q = 0 := by omega
    simp_all
  have : Nonempty {p : A // joint p = q} := Nat.card_pos_iff.mp hpos |>.1
  let p := Classical.choice this
  refine ⟨p.1, fun i => ?_⟩
  let v := Nat.card {p' : A // f i p' = f i p.1}
  have hv : 0 < v := Nat.card_pos_iff.mpr ⟨⟨⟨p.1, rfl⟩⟩, inferInstance⟩
  have hA : Fintype.card A = Fintype.card B * v := by
    rw [sum_card_fibers (f i)]
    simp only [h i _ (f i p.1), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, v, Nat.cast_id]
  have hi : size q ≤ Nat.card {a : A // g (f i a) = g (f i p.1)} :=
    Nat.card_le_card_of_injective (fun a : {a : A // joint a = q} =>
      (⟨a.1, congrFun (a.2.trans p.2.symm) i⟩ :
        {a : A // g (f i a) = g (f i p.1)})) (fun _ _ he => Subtype.ext (congrArg (fun a : {a : A // g (f i a) = g (f i p.1)} => a.1) he))
  rw [card_fibers_comp (f i) g _ v (fun b => h i b (f i p.1))] at hi
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [← hA, mul_assoc]
  exact hsum.trans (Nat.mul_le_mul_left _ hi)

private noncomputable def mappedFamily {X V : Type*} [Fintype X] [Fintype V]
    {k : ℕ} (s : {t : Finset V // t.card = k}) (P : X → Equiv.Perm V) :
    X → {t : Finset V // t.card = k} :=
  fun x => ⟨s.1.map (P x).toEmbedding, (Finset.card_map _).trans s.2⟩

private theorem mappedFamily_fibers {X V : Type*} [Fintype X] [Fintype V]
    {k : ℕ} (s : {t : Finset V // t.card = k}) (x y : X → {t : Finset V // t.card = k}) :
    Nat.card {P : X → Equiv.Perm V // mappedFamily s P = x} =
    Nat.card {P : X → Equiv.Perm V // mappedFamily s P = y} := by
  have hp (j : X) : ∃ e : Equiv.Perm V, (x j).1.map e.toEmbedding = (y j).1 :=
    Equiv.Perm.exists_map_finset_eq _ _ ((x j).2.trans (y j).2.symm)
  choose e he using hp
  let E : Equiv.Perm (X → Equiv.Perm V) :=
    { toFun := fun P j => (P j).trans (e j)
      invFun := fun P j => (P j).trans (e j).symm
      left_inv := by intro P; funext j; ext z; simp
      right_inv := by intro P; funext j; ext z; simp }
  apply Nat.card_congr (Equiv.subtypeEquiv E ?_)
  intro P
  constructor
  · intro h
    funext j
    apply Subtype.ext
    have hh := congrArg Subtype.val (congrFun h j)
    rw [← he j, ← hh]
    simp [mappedFamily, E, Finset.map_map]
  · intro h
    funext j
    apply Subtype.ext
    have hh := congrArg Subtype.val (congrFun h j)
    have hh' : ((s.1.map (P j).toEmbedding).map (e j).toEmbedding) =
        (x j).1.map (e j).toEmbedding := by
      rw [he j]
      simpa [mappedFamily, E, Finset.map_map] using hh
    exact Finset.map_injective _ hh'

/- In the cyclic square, the offset y − x is a transversal index for odd order.
For even order, pairing consecutive offsets gives layers of degree two. -/

private def Layer {m l : ℕ} [NeZero m] (p : ℕ) (h : m = p * l)
    (e : ZMod m × ZMod m) : Fin l :=
  ⟨(e.2 - e.1).val / p, by
    have hz := ZMod.val_lt (e.2 - e.1)
    have hz' : (e.2 - e.1).val < p*l := hz.trans_le h.le
    have hp : 0 < p := by
      by_contra! hn
      have hp0 : p = 0 := by omega
      simp [hp0] at hz'
    exact (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hz')⟩

private theorem layer_offset {m l p : ℕ} [NeZero m] (h : m = p * l)
    (i : Fin l) :
    Fintype.card {x : ZMod m // x.val / p = i.val} = p := by
  have hp : 0 < p := by
    have hm := NeZero.pos m
    rw [h] at hm
    exact Nat.pos_of_ne_zero (fun hh => by simp [hh] at hm)
  let e : {x : ZMod m // x.val / p = i.val} ≃ Fin p :=
    { toFun := fun x => ⟨x.1.val % p, Nat.mod_lt _ hp⟩
      invFun := fun r =>
        ⟨((p * i.val + r.val : ℕ) : ZMod m), by
          have hx : p * i.val + r.val < m := by
            rw [h]
            have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt i.isLt)
            rw [Nat.mul_succ] at this
            omega
          rw [ZMod.val_natCast_of_lt hx]
          exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm i.val p]; omega)
            (by rw [Nat.mul_comm (i.val+1) p, Nat.mul_add, mul_one]; omega)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        dsimp
        have hh : p*i.val + x.1.val % p = x.1.val := by
          simpa only [x.2, Nat.add_comm] using Nat.mod_add_div x.1.val p
        rw [hh, ZMod.natCast_zmod_val]
      right_inv := by
        intro r
        apply Fin.ext
        dsimp
        rw [ZMod.val_natCast_of_lt (by
          rw [h]
          have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt i.isLt)
          rw [Nat.mul_succ] at this
          omega)]
        simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt] }
  simpa using Fintype.card_congr e

private theorem layer_row {m l p : ℕ} [NeZero m] (h : m = p * l)
    (x : ZMod m) (i : Fin l) :
    Fintype.card {y : ZMod m // Layer p h (x,y) = i} = p := by
  refine Eq.trans ?_ (layer_offset h i)
  exact Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.subRight x) (by intro y; exact Fin.ext_iff))

private theorem layer_col {m l p : ℕ} [NeZero m] (h : m = p * l)
    (y : ZMod m) (i : Fin l) :
    Fintype.card {x : ZMod m // Layer p h (x,y) = i} = p := by
  refine Eq.trans ?_ (layer_offset h i)
  exact Fintype.card_congr
    (Equiv.subtypeEquiv ((Equiv.neg _).trans (Equiv.addLeft y))
      (by
        intro x
        rw [Fin.ext_iff]
        change (y-x).val / p = _ ↔ (y + -x).val / p = _
        rw [sub_eq_add_neg]))

private theorem layer_sym_odd {m : ℕ} [NeZero m] (hm : Odd m)
    (z : ZMod m) (i : Fin m) :
    Fintype.card {x : ZMod m // Layer 1 (one_mul m).symm (x,z-x) = i} = 1 := by
  let u := ZMod.unitOfCoprime 2 hm.coprime_two_left
  let e : Equiv.Perm (ZMod m) :=
    { toFun := fun x => z - u.val * x
      invFun := fun v => (↑u⁻¹ : ZMod m) * (z - v)
      left_inv := by intro x; simp [← mul_assoc]
      right_inv := by intro x; simp [← mul_assoc] }
  refine Eq.trans ?_ (layer_offset (one_mul m).symm i)
  refine Fintype.card_congr (Equiv.subtypeEquiv e ?_)
  intro x
  rw [Fin.ext_iff]
  change (z-x-x).val / 1 = _ ↔ (z - u.val * x).val / 1 = _
  have hu : u.val = (2 : ZMod m) := by simp [u]
  rw [hu]
  rw [show z-x-x = z - 2*x by ring]

private theorem even_layer_value {l : ℕ} [NeZero (2*l)]
    (z x : ZMod (2*l)) (i : Fin l) :
    Layer 2 rfl (x,z-x) = i ↔ z - x - x = ((2*i.val + z.val % 2 : ℕ) : ZMod (2*l)) := by
  have hi : 2 * i.val + z.val % 2 < 2*l := by omega
  let f := ZMod.castHom (dvd_mul_right 2 l) (ZMod 2)
  have hf (a : ZMod (2*l)) : (f a).val = a.val % 2 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast, ZMod.val_natCast]
  have hpar : (z-x-x).val % 2 = z.val % 2 := by
    rw [← hf, ← hf, map_sub, map_sub]
    have hh : f x + f x = 0 := by
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [← two_mul, hz, zero_mul]
    rw [sub_sub, hh, sub_zero]
  rw [Fin.ext_iff]
  change (z-x-x).val / 2 = _ ↔ _
  rw [← (ZMod.val_injective (2*l)).eq_iff, ZMod.val_natCast_of_lt hi]
  omega

private theorem double_kernel {l : ℕ} [NeZero (2*l)] :
    Fintype.card {x : ZMod (2*l) // x+x = 0} = 2 := by
  have hl : 0 < l := by have := NeZero.pos (2*l); omega
  have hv (x : ZMod (2*l)) : x+x = 0 ↔ x.val = 0 ∨ x.val = l := by
    have hxl := ZMod.val_lt x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    rw [show x.val + x.val = 2*x.val by omega, Nat.mul_dvd_mul_iff_left (by decide)]
    constructor
    · rintro ⟨j,hj⟩
      have hj' : j < 2 := by
        by_contra! hh
        have := Nat.mul_le_mul_left l hh
        omega
      interval_cases j <;> simp_all
    · rintro (h | h) <;> simp [h]
  let e : {x : ZMod (2*l) // x+x = 0} ≃ Fin 2 :=
    { toFun := fun x => if x.1.val = 0 then 0 else 1
      invFun := fun i =>
        if i = 0 then ⟨0, by simp⟩
        else ⟨(l : ZMod (2*l)), (hv _).2 (Or.inr (ZMod.val_natCast_of_lt (by omega)))⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply ZMod.val_injective _
        rcases (hv x.1).1 x.2 with ho | ho
        · simp [ho]
        · simp [ho, hl.ne', ZMod.val_natCast_of_lt (show l < 2*l by omega)]
      right_inv := by
        intro i
        fin_cases i <;> simp [ZMod.val_natCast_of_lt (show l < 2*l by omega), hl.ne'] }
  simpa using Fintype.card_congr e

private theorem layer_sym_even {l : ℕ} [NeZero (2*l)]
    (z : ZMod (2*l)) (i : Fin l) :
    Fintype.card {x : ZMod (2*l) // Layer 2 rfl (x,z-x) = i} = 2 := by
  let w : ZMod (2*l) := (2*i.val + z.val % 2 : ℕ)
  let u : ZMod (2*l) := (z.val / 2 + l - i.val : ℕ)
  have hlu : i.val ≤ z.val / 2 + l := by omega
  have hz : ((2 * (z.val / 2) + z.val % 2 : ℕ) : ZMod (2*l)) = z := by
    rw [show 2 * (z.val / 2) + z.val % 2 = z.val by omega, ZMod.natCast_zmod_val]
  have hu : z-u-u = w := by
    dsimp [u, w]
    rw [Nat.cast_sub hlu, Nat.cast_add]
    push_cast at hz ⊢
    have hh : (2 : ZMod (2*l)) * (l : ZMod (2*l)) = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_self (2*l))
    linear_combination -hh - hz
  refine Eq.trans ?_ (double_kernel (l := l))
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.subRight u) ?_)
  intro x
  rw [even_layer_value]
  change z-x-x = w ↔ (x-u)+(x-u) = 0
  constructor
  · intro hh
    linear_combination hu - hh
  · intro hh
    linear_combination hu - hh

/- The reserve supplies the missing degree in every line. On the first b layers
use one coarse row at a time and shift its selected symbols to the columns. -/

private inductive Axis
  | row | col | sym

private def coarse {G : Type*} [Add G] (axis : Axis) (offset : G) (xy : G×G) : G :=
  match axis with
  | .row => xy.1
  | .col => xy.2
  | .sym => xy.1 + xy.2 + offset

private theorem tally_left {G H : Type*} [Fintype G] [Fintype H]
    (g : G) (P : G×H → Prop) :
    tally (fun xy => xy.1 = g ∧ P xy) = tally (fun h => P (g,h)) := by
  rw [tally_eq_card, tally_eq_card]
  exact Nat.card_congr
    { toFun := fun xy => ⟨xy.1.2, by
        have ht : xy.1 = (g,xy.1.2) := Prod.ext xy.2.1 rfl
        exact ht ▸ xy.2.2⟩
      invFun := fun h => ⟨(g,h.1), rfl, h.2⟩
      left_inv := fun xy => Subtype.ext (Prod.ext xy.2.1.symm rfl)
      right_inv := fun _ => rfl }

private theorem tally_swap {A B : Type*} [Fintype A] [Fintype B] (P : A×B → Prop) :
    tally P = tally (fun ba : B×A => P (ba.2,ba.1)) :=
  tally_equiv (Equiv.prodComm A B) (fun _ => Iff.rfl)

private theorem tally_coarse {b : ℕ} [NeZero b] (axis : Axis) (offset w : ZMod b) :
    tally (fun xy : ZMod b × ZMod b => coarse axis offset xy = w) = b := by
  cases axis with
  | row =>
    rw [show (fun xy : ZMod b × ZMod b => coarse .row offset xy = w) =
        (fun xy => xy.1 = w ∧ True) by funext xy; simp [coarse]]
    rw [tally_left, tally_constant, if_pos trivial, ZMod.card]
  | col =>
    rw [tally_swap]
    rw [show (fun xy : ZMod b × ZMod b => coarse .col offset (xy.2,xy.1) = w) =
        (fun xy => xy.1 = w ∧ True) by funext xy; simp [coarse]]
    rw [tally_left, tally_constant, if_pos trivial, ZMod.card]
  | sym =>
    rw [tally_pair]
    trans ∑ _ : ZMod b, 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Eq.trans (tally_congr (Q := fun j : ZMod b => j = w-i-offset) ?_) (tally_eq _)
      intro j
      change i+j+offset = w ↔ j = w-i-offset
      constructor <;> intro h <;> (apply eq_of_sub_eq_zero; linear_combination h)
    · simp

private theorem sum_regular {A I : Type*} [Fintype A] [Fintype I] (f : A → I)
    (v : I → ℕ) (p : ℕ) (hf : ∀ i, Nat.card {a : A // f a = i} = p) :
    (∑ a : A, v (f a)) = p * ∑ i : I, v i := by
  rw [← (Equiv.sigmaFiberEquiv f).sum_comp]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : Fintype.card {a : A // f a = i} = p := Nat.card_eq_fintype_card.symm.trans (hf i)
  have he (a : {a : A // f a = i}) : v (f a.1) = v i := congrArg v a.2
  change (∑ a : {a : A // f a = i}, v (f a.1)) = _
  calc
    _ = ∑ _ : {a : A // f a = i}, v i := Finset.sum_congr rfl (fun a _ => he a)
    _ = _ := by simp [hc]

private theorem lift_tally {E G X : Type*} [Fintype E] [Fintype G]
    [DecidableEq X] (f : E → X) (x : X) (P : E → G → Prop) :
    tally (fun t : E×G => f t.1 = x ∧ P t.1 t.2) =
      ∑ e : {e : E // f e = x}, tally (P e.1) := by
  let T : {t : E×G // f t.1 = x} ≃ ({e : E // f e = x} × G) :=
    { toFun := fun t => (⟨t.1.1,t.2⟩,t.1.2)
      invFun := fun t => ⟨(t.1.1,t.2),t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [tally_fiber (fun t : E×G => f t.1) x]
  refine (tally_equiv T (Q := fun t => P t.1.1 t.2) (fun _ => Iff.rfl)).trans ?_
  exact tally_pair _

private theorem tally_layer_window {l b f : ℕ} (h : b+f ≤ l) :
    tally (fun j : Fin l => b ≤ j.val ∧ j.val < b+f) = f := by
  have hsplit : tally (fun j : Fin l => j.val < b+f) =
      tally (fun j : Fin l => j.val < b) +
        tally (fun j : Fin l => b ≤ j.val ∧ j.val < b+f) := by
    refine (tally_congr (Q := fun j : Fin l =>
      j.val < b ∨ (b ≤ j.val ∧ j.val < b+f)) (fun j => by omega)).trans ?_
    exact tally_or (fun j hh => by omega)
  rw [tally_fin_lt h, tally_fin_lt (show b ≤ l by omega)] at hsplit
  omega

private theorem initial_layers {l b : ℕ} [NeZero b] (h : b ≤ l) (g : ℕ → ℕ) :
    (∑ j : Fin l, if j.val < b then g j.val else 0) = ∑ u : ZMod b, g u.val := by
  let e : {j : Fin l // j.val < b} ≃ ZMod b :=
    { toFun := fun j => (j.1.val : ZMod b)
      invFun := fun u => ⟨⟨u.val, u.val_lt.trans_le h⟩,u.val_lt⟩
      left_inv := by intro j; exact Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt j.2))
      right_inv := by intro u; exact ZMod.natCast_zmod_val u }
  calc
    _ = ∑ j ∈ (Finset.univ : Finset (Fin l)).filter (fun j => j.val < b), g j.val := by
      rw [Finset.sum_filter]
    _ = ∑ j : {j : Fin l // j.val < b}, g j.1.val :=
      (Finset.sum_subtype (s := Finset.univ.filter (fun j : Fin l => j.val < b))
        (p := fun j : Fin l => j.val < b) (by simp) (fun j => g j.val))
    _ = _ := by
      refine (Finset.sum_congr rfl (fun j _ => (congrArg g (ZMod.val_natCast_of_lt j.2)).symm)).trans ?_
      exact e.sum_comp (fun u => g u.val)

private def patchShift {b l : ℕ} (j : Fin l) : ZMod b :=
  if j.val < b then -(j.val : ZMod b) else 0

private def patchMask {b l : ℕ} (f r : ℕ) (j : Fin l) (xy : ZMod b × ZMod b) : Prop :=
  (j.val < b ∧ xy.1 = (j.val : ZMod b) ∧ (xy.2-xy.1).val < r) ∨
    (b ≤ j.val ∧ j.val < b+f)

private theorem patch_partial {b r : ℕ} [NeZero b] (hr : r ≤ b)
    (axis : Axis) (w : ZMod b) :
    (∑ j : ZMod b, tally (fun xy : ZMod b × ZMod b =>
      coarse axis (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r)) = r := by
  have ht (j : ZMod b) :
      tally (fun y : ZMod b => (y-j).val < r) = r :=
    (tally_equiv (Equiv.subRight j) (Q := fun u => u.val < r) (fun _ => Iff.rfl)).trans
      (tally_zmod_lt hr)
  have hs :
      tally (fun j : ZMod b => (w-j).val < r) = r :=
    (tally_equiv ((Equiv.neg _).trans (Equiv.addLeft w))
      (Q := fun u : ZMod b => u.val < r) (by intro j; change (w-j).val < r ↔ (w + -j).val < r; rw [sub_eq_add_neg])).trans
      (tally_zmod_lt hr)
  cases axis with
  | row =>
    have hh (j : ZMod b) : tally (fun xy : ZMod b × ZMod b =>
        coarse .row (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r) =
        if j = w then r else 0 := by
      rw [tally_congr (Q := fun xy : ZMod b × ZMod b =>
        xy.1 = j ∧ (j = w ∧ (xy.2-xy.1).val < r))
        (by intro xy; simp only [coarse]; aesop), tally_left]
      by_cases hj : j = w <;> simp [hj, ht, tally_constant]
    simp_rw [hh]
    simp
  | col =>
    have hh (j : ZMod b) : tally (fun xy : ZMod b × ZMod b =>
        coarse .col (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r) =
        if (w-j).val < r then 1 else 0 := by
      rw [tally_congr (Q := fun xy : ZMod b × ZMod b =>
        xy.1 = j ∧ (xy.2 = w ∧ (xy.2-xy.1).val < r)) (by intro xy; simp [coarse, and_left_comm]),
        tally_left]
      by_cases h : (w-j).val < r
      · rw [if_pos h, ← tally_eq w]
        exact tally_congr (fun y => by change y = w ∧ (y-j).val < r ↔ y = w; by_cases hy : y = w <;> simp [hy,h])
      · rw [if_neg h]
        refine (tally_congr (Q := fun _ : ZMod b => False) (fun y => ?_)).trans (by simp [tally_constant])
        exact ⟨fun hh => h (hh.1 ▸ hh.2), False.elim⟩
    simp_rw [hh]
    unfold tally at hs
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hs
    by_cases h : (w-j).val < r
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm
  | sym =>
    have hh (j : ZMod b) :
        (fun xy : ZMod b × ZMod b =>
          coarse .sym (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r) =
        (fun xy : ZMod b × ZMod b =>
          coarse .col (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r) := by
      funext xy
      apply propext
      simp only [coarse]
      by_cases h : xy.1 = j
      · simp [h, add_assoc]
      · simp [h]
    simp_rw [hh]
    -- This is the same count as a column because the offset removes the fixed row.
    have hc (j : ZMod b) : tally (fun xy : ZMod b × ZMod b =>
        coarse .col (-j) xy = w ∧ xy.1 = j ∧ (xy.2-xy.1).val < r) =
        if (w-j).val < r then 1 else 0 := by
      rw [tally_congr (Q := fun xy : ZMod b × ZMod b =>
        xy.1 = j ∧ (xy.2 = w ∧ (xy.2-xy.1).val < r)) (by intro xy; simp [coarse, and_left_comm]),
        tally_left, tally_congr (Q := fun y : ZMod b => (w-j).val < r ∧ y = w)
          (by intro y; by_cases hy : y = w <;> simp [hy])]
      by_cases hy : (w-j).val < r
      · simp only [hy, true_and, if_true, tally_eq]
      · simp [hy, tally_constant]
    simp_rw [hc]
    unfold tally at hs
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hs
    by_cases h : (w-j).val < r
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm

private theorem patch_count {b l f r : ℕ} [NeZero b] (hl : b+f ≤ l) (hr : r ≤ b)
    (axis : Axis) (w : ZMod b) :
    (∑ j : Fin l, tally (fun xy : ZMod b × ZMod b =>
      coarse axis (patchShift j) xy = w ∧ patchMask f r j xy)) = r + b*f := by
  have hp (j : Fin l) : tally (fun xy : ZMod b × ZMod b =>
      coarse axis (patchShift j) xy = w ∧ patchMask f r j xy) =
      (if j.val < b then tally (fun xy : ZMod b × ZMod b =>
        coarse axis (-(j.val : ZMod b)) xy = w ∧ xy.1 = (j.val : ZMod b) ∧
          (xy.2-xy.1).val < r) else 0) +
        (if b ≤ j.val ∧ j.val < b+f then b else 0) := by
    by_cases h : j.val < b
    · simp [patchMask, patchShift, h, Nat.not_le_of_lt h]
    · have hh : b ≤ j.val := Nat.le_of_not_gt h
      by_cases hf : j.val < b+f
      · simp [patchMask, patchShift, h, hh, hf, tally_coarse]
      · simp [patchMask, patchShift, h, hf, tally_constant]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  have hinit := initial_layers (b := b) (show b ≤ l by omega) (fun j =>
    tally (fun xy : ZMod b × ZMod b =>
      coarse axis (-(j : ZMod b)) xy = w ∧ xy.1 = (j : ZMod b) ∧ (xy.2-xy.1).val < r))
  rw [hinit]
  have hd : (∑ j : Fin l, if b ≤ j.val ∧ j.val < b+f then b else 0) = b*f := by
    calc
      _ = b * tally (fun j : Fin l => b ≤ j.val ∧ j.val < b+f) := by
        unfold tally
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by by_cases h : b ≤ j.val ∧ j.val < b+f <;> simp [h])
      _ = _ := congrArg (b * ·) (tally_layer_window hl)
  rw [hd]
  congr 1
  simpa only [ZMod.natCast_zmod_val] using patch_partial hr axis w

/- A common permutation of each fine symbol fiber couples the b choices so that
each bulk cell is selected by exactly a of them. -/

private noncomputable def baseSlots {b q a : ℕ} [NeZero b] (ha : a ≤ b) (c : ZMod b) :
    {s : Finset (ZMod b × Fin q) // s.card = a*q} :=
  let F : Finset (ZMod b) := Finset.univ.filter (fun z : ZMod b => (z+c).val < a)
  ⟨F ×ˢ Finset.univ, by
    have hc : tally (fun z : ZMod b => (z+c).val < a) = a :=
      (tally_equiv (Equiv.addRight c) (Q := fun z => z.val < a) (fun _ => Iff.rfl)).trans
        (tally_zmod_lt ha)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← tally_subset F]
    exact congrArg (· * q) ((tally_congr (fun z => by simp [F])).trans hc)⟩

private noncomputable def bulkMask {E X V : Type*} (s : E → X) (P : E → Prop)
    (η : ∀ x : X, {e : E // s e = x ∧ P e} ≃ V)
    (T : X → Finset V) (e : E) : Prop :=
  ∃ h : P e, η (s e) ⟨e, rfl, h⟩ ∈ T (s e)

private theorem bulk_symbol {E X V : Type*} [Fintype E] [Fintype V]
    (s : E → X) (P : E → Prop) (η : ∀ x : X, {e : E // s e = x ∧ P e} ≃ V)
    (T : X → Finset V) (x : X) :
    tally (fun e => s e = x ∧ bulkMask s P η T e) = (T x).card := by
  rw [tally_eq_card]
  refine (Nat.card_congr (f := ?_)).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe (T x)))
  let h₁ : {e : E // s e = x ∧ bulkMask s P η T e} →
      {e : E // s e = x ∧ P e} := fun e => ⟨e.1, e.2.1, e.2.2.choose⟩
  have he (e : E) (hs : s e = x) (hp : P e) :
      bulkMask s P η T e ↔ η x ⟨e, hs, hp⟩ ∈ T x := by
    subst x
    exact ⟨fun h => h.choose_spec, fun h => ⟨hp,h⟩⟩
  refine
    { toFun := fun e => ⟨η x (h₁ e), (he e.1 e.2.1 e.2.2.choose).1 e.2.2⟩
      invFun := fun v => ⟨(η x).symm v.1, ((η x).symm v.1).2.1,
        (he _ ((η x).symm v.1).2.1 ((η x).symm v.1).2.2).2 (by simpa using v.2)⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e
    apply Subtype.ext
    change ((η x).symm (η x (h₁ e))).1 = e.1
    rw [Equiv.symm_apply_apply]
  · intro v
    apply Subtype.ext
    change η x ((η x).symm v.1) = v.1
    exact (η x).apply_symm_apply _

private theorem bulk_mask_injective {E X V : Type*} (s : E → X) (P : E → Prop)
    (η : ∀ x : X, {e : E // s e = x ∧ P e} ≃ V)
    (S T : X → Finset V) (h : ∀ e, bulkMask s P η S e ↔ bulkMask s P η T e) :
    S = T := by
  funext x
  ext v
  have he (x : X) (e : {e : E // s e = x ∧ P e}) (A : X → Finset V) :
      bulkMask s P η A e.1 ↔ η x e ∈ A x := by
    obtain ⟨e,hs,hp⟩ := e
    subst x
    exact ⟨fun hh => hh.choose_spec, fun hh => ⟨hp,hh⟩⟩
  let e := (η x).symm v
  simpa only [e, Equiv.apply_symm_apply] using ((he x e S).symm.trans ((h e.1).trans (he x e T)))


private theorem bulk_balanced {E X : Type*} [Fintype E] [Fintype X]
    {b a q : ℕ} [NeZero b] (ha : a ≤ b)
    (s f : E → X) (P : E → Prop) (η : ∀ x : X, {e : E // s e = x ∧ P e} ≃ ZMod b × Fin q)
    (A : X → Equiv.Perm (ZMod b × Fin q)) (x : X) (d : ℕ)
    (hd : tally (fun e => f e = x ∧ P e) = d) :
    (∑ c : ZMod b, tally (fun e => f e = x ∧
      bulkMask s P η (fun y => (mappedFamily (baseSlots ha c) A y).1) e)) = a*d := by
  unfold tally
  rw [Finset.sum_comm]
  have hlocal (e : E) :
      (∑ c : ZMod b, if f e = x ∧
        bulkMask s P η (fun y => (mappedFamily (baseSlots ha c) A y).1) e then 1 else 0) =
        if f e = x ∧ P e then a else 0 := by
    by_cases he : f e = x ∧ P e
    · have hP := he.2
      let v := (A (s e)).symm (η (s e) ⟨e,rfl,hP⟩)
      have hsel (c : ZMod b) : bulkMask s P η (fun y =>
          (mappedFamily (baseSlots ha c) A y).1) e ↔ (v.1+c).val < a := by
        unfold bulkMask mappedFamily baseSlots
        simp only [Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_,u,hu,heq⟩
          have huv : u = v := (A (s e)).injective (heq.trans ((A (s e)).apply_symm_apply _).symm)
          rwa [huv] at hu
        · intro hv
          exact ⟨hP,v,hv,(A (s e)).apply_symm_apply _⟩
      have ht : tally (fun c : ZMod b => (v.1+c).val < a) = a :=
        (tally_equiv (Equiv.addLeft v.1) (Q := fun c => c.val < a) (fun _ => Iff.rfl)).trans
          (tally_zmod_lt ha)
      rw [if_pos he]
      refine Eq.trans ?_ ht
      unfold tally
      apply Finset.sum_congr rfl
      intro c _
      have iffH := (and_iff_right he.1).trans (hsel c)
      by_cases h : (v.1+c).val < a
      · exact (if_pos (iffH.mpr h)).trans (if_pos h).symm
      · exact (if_neg (fun hh => h (iffH.mp hh))).trans (if_neg h).symm
    · exact (Finset.sum_eq_zero (fun c _ => if_neg (fun h => he ⟨h.1,h.2.choose⟩))).trans (if_neg he).symm
  calc
    _ = ∑ e : E, if f e = x ∧ P e then a else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      refine Eq.trans ?_ (hlocal e)
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases h : f e = x ∧ bulkMask s P η (fun y => (mappedFamily (baseSlots ha c) A y).1) e
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    _ = a * tally (fun e => f e = x ∧ P e) := by
      unfold tally
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by by_cases h : f e = x ∧ P e <;> simp [h])
    _ = _ := congrArg (a * ·) hd

private noncomputable def degreeProfile {E X V : Type*} [Fintype E]
    (row col sym : E → X) (P : E → Prop) (η : ∀ x : X, {e : E // sym e = x ∧ P e} ≃ V)
    (d : ℕ) (h : ∀ x, tally (fun e => row e = x ∧ P e) = d ∧ tally (fun e => col e = x ∧ P e) = d)
    {u : ℕ} (T : X → {S : Finset V // S.card = u}) :
    (X → Fin (d+1)) × (X → Fin (d+1)) :=
  let M := bulkMask sym P η (fun x => (T x).1)
  (fun x => ⟨tally (fun e => row e = x ∧ M e), Nat.lt_succ_of_le
      ((tally_mono (Q := fun e => row e = x ∧ P e) (fun _ he => ⟨he.1,he.2.choose⟩)).trans_eq (h x).1)⟩,
   fun x => ⟨tally (fun e => col e = x ∧ M e), Nat.lt_succ_of_le
      ((tally_mono (Q := fun e => col e = x ∧ P e) (fun _ he => ⟨he.1,he.2.choose⟩)).trans_eq (h x).2)⟩)

/- Transport the two-coordinate grid to Fin n and inject the choices into plexes. -/

private def fine {G : Type*} [Add G] (axis : Axis) (xy : G×G) : G :=
  match axis with
  | .row => xy.1
  | .col => xy.2
  | .sym => xy.1 + xy.2

private theorem fine_layer {m l p : ℕ} [NeZero m] {h : m = p*l}
    (hs : ∀ (z : ZMod m) (i : Fin l),
      Fintype.card {x : ZMod m // Layer p h (x,z-x) = i} = p)
    (axis : Axis) (x : ZMod m) (j : Fin l) :
    Nat.card {e : {e : ZMod m×ZMod m // fine axis e = x} // Layer p h e.1 = j} = p := by
  cases axis with
  | row =>
    let T : {e : ZMod m×ZMod m // fine .row e = x} ≃ ZMod m :=
      { toFun := fun e => e.1.2
        invFun := fun y => ⟨(x,y),rfl⟩
        left_inv := fun e => Subtype.ext (Prod.ext e.2.symm rfl)
        right_inv := fun _ => rfl }
    refine (Nat.card_congr (Equiv.subtypeEquiv T ?_)).trans
      (Nat.card_eq_fintype_card.trans (layer_row h x j))
    intro e
    have he : e.1 = (x,e.1.2) := Prod.ext e.2 rfl
    change Layer p h e.1 = j ↔ Layer p h (x,e.1.2) = j
    rw [← he]
  | col =>
    let T : {e : ZMod m×ZMod m // fine .col e = x} ≃ ZMod m :=
      { toFun := fun e => e.1.1
        invFun := fun y => ⟨(y,x),rfl⟩
        left_inv := fun e => Subtype.ext (Prod.ext rfl e.2.symm)
        right_inv := fun _ => rfl }
    refine (Nat.card_congr (Equiv.subtypeEquiv T ?_)).trans
      (Nat.card_eq_fintype_card.trans (layer_col h x j))
    intro e
    have he : e.1 = (e.1.1,x) := Prod.ext rfl e.2
    change Layer p h e.1 = j ↔ Layer p h (e.1.1,x) = j
    rw [← he]
  | sym =>
    have hxy (e : {e : ZMod m×ZMod m // fine .sym e = x}) : x-e.1.1 = e.1.2 := by
      have he : e.1.1 + e.1.2 = x := e.2
      apply sub_eq_iff_eq_add.mpr
      exact he.symm.trans (add_comm _ _)
    let T : {e : ZMod m×ZMod m // fine .sym e = x} ≃ ZMod m :=
      { toFun := fun e => e.1.1
        invFun := fun y => ⟨(y,x-y),by simp [fine]⟩
        left_inv := fun e => Subtype.ext (Prod.ext rfl (hxy e))
        right_inv := fun _ => rfl }
    refine (Nat.card_congr (Equiv.subtypeEquiv T ?_)).trans
      (Nat.card_eq_fintype_card.trans (hs x j))
    intro e
    change Layer p h e.1 = j ↔ Layer p h (e.1.1,x-e.1.1) = j
    rw [hxy]

private theorem tally_fin_ge {l h : ℕ} (hh : h ≤ l) :
    tally (fun i : Fin l => h ≤ i.val) = l-h := by
  have he : tally (fun _ : Fin l => True) =
      tally (fun i : Fin l => i.val < h) + tally (fun i : Fin l => h ≤ i.val) := by
    refine (tally_congr (Q := fun i : Fin l => i.val < h ∨ h ≤ i.val)
      (fun i => ⟨fun _ => lt_or_ge .., fun _ => trivial⟩)).trans ?_
    exact tally_or (fun i h => (not_le_of_gt h.1) h.2)
  rw [tally_fin_lt hh, tally_constant, if_pos trivial, Fintype.card_fin] at he
  omega

private theorem tally_bulk_fine {E X : Type*} [Fintype E] [DecidableEq X]
    {l p r q b : ℕ} (L : E → Fin l) (f : E → X) (x : X)
    (hL : ∀ j, Nat.card {e : {e : E // f e = x} // L e.1 = j} = p)
    (hl : l = r+b*q) :
    tally (fun e => f e = x ∧ r ≤ (L e).val) = b*(p*q) := by
  rw [tally_fiber f x, tally_regular (fun e : {e : E // f e = x} => L e.1)
    (fun j => r ≤ j.val) p hL, tally_fin_ge (by omega)]
  rw [hl, Nat.add_sub_cancel_left]
  ac_rfl

private noncomputable def plexSet {E : Type*} [Fintype E] (P : E → Prop) : Finset E :=
  Finset.univ.filter P

private theorem countPlex_transport {b m : ℕ} [NeZero b] [NeZero m] (n : ℕ) (hn : n = b*m)
    (shift : ZMod m × ZMod m → ZMod b) (k : ℕ) (C : Type*) [Fintype C]
    (mask : C → (ZMod m × ZMod m) × (ZMod b × ZMod b) → Prop)
    (hinj : Function.Injective (fun c => plexSet (mask c)))
    (hk : ∀ c axis i x,
      tally (fun e : (ZMod m × ZMod m) × (ZMod b × ZMod b) =>
        fine axis e.1 = x ∧ coarse axis (shift e.1) e.2 = i ∧ mask c e) = k) :
    ∃ L : Fin n → Fin n → Fin n, OMA.S_mo_194467.IsLatin L ∧
      Fintype.card C ≤ OMA.S_mo_194467.plexCount L k := by
  let e : ZMod b × ZMod m ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  let L : Fin n → Fin n → Fin n := fun i j =>
    let r := e.symm i
    let c := e.symm j
    e (r.1+c.1+shift (r.2,c.2),r.2+c.2)
  have hLatin : OMA.S_mo_194467.IsLatin L := by
    constructor
    · intro i
      apply Finite.injective_iff_bijective.mp
      intro j j' hj
      have hp := e.injective hj
      have h₂ : (e.symm j).2 = (e.symm j').2 := add_left_cancel (congrArg Prod.snd hp)
      have hh := congrArg Prod.fst hp
      dsimp at hh
      rw [h₂] at hh
      exact e.symm.injective (Prod.ext (add_left_cancel (add_right_cancel hh)) h₂)
    · intro j
      apply Finite.injective_iff_bijective.mp
      intro i i' hi
      have hp := e.injective hi
      have h₂ : (e.symm i).2 = (e.symm i').2 := add_right_cancel (congrArg Prod.snd hp)
      have hh := congrArg Prod.fst hp
      dsimp at hh
      rw [h₂] at hh
      exact e.symm.injective (Prod.ext (add_right_cancel (add_right_cancel hh)) h₂)
  let E : ((ZMod m × ZMod m) × (ZMod b × ZMod b)) ≃ (Fin n × Fin n) :=
    { toFun := fun t => (e (t.2.1,t.1.1),e (t.2.2,t.1.2))
      invFun := fun z => (((e.symm z.1).2,(e.symm z.2).2),((e.symm z.1).1,(e.symm z.2).1))
      left_inv := fun t => by rcases t with ⟨⟨x,y⟩,⟨i,j⟩⟩; simp
      right_inv := fun z => by rcases z with ⟨r,c⟩; simp }
  let S (c : C) := (plexSet (mask c)).map E.toEmbedding
  have hP (c : C) : OMA.S_mo_194467.IsPlex L k (S c) := by
    let out (a : Axis) (z : Fin n × Fin n) : Fin n :=
      match a with
      | .row => z.1
      | .col => z.2
      | .sym => L z.1 z.2
    have hcount (a : Axis) (w : Fin n) :
        ((S c).filter (fun z => out a z = w)).card = k := by
      have ht : ((S c).filter (fun z => out a z = w)).card =
          tally (fun z => out a z = w ∧ z ∈ S c) := by
        refine (tally_subset ((S c).filter (fun z => out a z = w))).symm.trans ?_
        exact tally_congr (fun z => ⟨fun h => ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp h).1⟩,
          fun h => Finset.mem_filter.mpr ⟨h.2,h.1⟩⟩)
      rw [ht]
      refine (tally_equiv E.symm (Q := fun t =>
        fine a t.1 = (e.symm w).2 ∧ coarse a (shift t.1) t.2 = (e.symm w).1 ∧ mask c t)
        ?_).trans (hk c a _ _)
      intro z
      have hmem : z ∈ S c ↔ mask c (E.symm z) := by
        change z ∈ (plexSet (mask c)).map E.toEmbedding ↔ _
        rw [Finset.mem_map]
        constructor
        · rintro ⟨v,hv,he⟩
          have hv' : v = E.symm z := E.injective (he.trans (E.apply_symm_apply z).symm)
          exact (Finset.mem_filter.mp hv).2 |> (fun h => hv' ▸ h)
        · intro h
          exact ⟨E.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, E.apply_symm_apply z⟩
      have eqp (p q : ZMod b × ZMod m) : p = q ↔ p.2 = q.2 ∧ p.1 = q.1 :=
        ⟨fun h => ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩,fun h => Prod.ext h.2 h.1⟩
      have hback (v : Fin n) : v = w ↔ e.symm v = e.symm w := e.symm.injective.eq_iff.symm
      have hforw (v : ZMod b × ZMod m) : e v = w ↔ v = e.symm w := by
        rw [hback, e.symm_apply_apply]
      have hadd : out a z = w ↔
          fine a (E.symm z).1 = (e.symm w).2 ∧
            coarse a (shift (E.symm z).1) (E.symm z).2 = (e.symm w).1 := by
        cases a with
        | row => exact (hback z.1).trans (eqp (e.symm z.1) (e.symm w))
        | col => exact (hback z.2).trans (eqp (e.symm z.2) (e.symm w))
        | sym =>
          exact (hforw _).trans (eqp _ _)
      rw [hmem, hadd, and_assoc]
    exact ⟨hcount .row, hcount .col, hcount .sym⟩
  refine ⟨L, hLatin, ?_⟩
  have hj : Fintype.card C ≤
      Fintype.card {s : Finset (Fin n × Fin n) // OMA.S_mo_194467.IsPlex L k s} :=
    Fintype.card_le_of_injective (fun c => ⟨S c,hP c⟩)
      (fun c c' he => hinj (Finset.map_injective _ (congrArg
        (fun z : {s : Finset (Fin n × Fin n) // OMA.S_mo_194467.IsPlex L k s} => z.1) he)))
  rwa [Fintype.card_subtype] at hj

/- Choose the block patterns independently while keeping their row and column
profiles and their fixed symbol quotas. -/

private theorem bulk_lift {E G X : Type*} [Fintype E] [Fintype G] [Add G] [Zero G]
    (axis : Axis) (i : G) (f : E → X) (x : X) (shift : E → G)
    (M : G×G → E → Prop) (h : ∀ uv e, M uv e → shift e = 0) :
    tally (fun z : E×(G×G) => f z.1 = x ∧ coarse axis (shift z.1) z.2 = i ∧ M z.2 z.1) =
      ∑ uv : G×G, if coarse axis 0 uv = i then tally (fun e => f e = x ∧ M uv e) else 0 := by
  rw [tally_swap, tally_pair]
  refine Finset.sum_congr rfl (fun uv _ => ?_)
  have he (e : E) : f e = x ∧ coarse axis (shift e) uv = i ∧ M uv e ↔
      coarse axis 0 uv = i ∧ (f e = x ∧ M uv e) := by
    constructor
    · rintro ⟨hf,hc,hm⟩
      rw [h uv e hm] at hc
      exact ⟨hc,hf,hm⟩
    · rintro ⟨hc,hf,hm⟩
      rw [h uv e hm]
      exact ⟨hf,hc,hm⟩
  refine (tally_congr he).trans ?_
  by_cases hh : coarse axis 0 uv = i <;> simp [hh, tally_constant]

private theorem sum_fix_left {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] (i : G) (f : G×H → ℕ) :
    (∑ uv : G×H, if uv.1 = i then f uv else 0) = ∑ v : H, f (i,v) := by
  rw [Fintype.sum_prod_type]
  trans ∑ u : G, if u = i then (∑ v : H, f (u,v)) else 0
  · exact Finset.sum_congr rfl (fun u _ => by by_cases hu : u = i <;> simp [hu])
  · simp

private theorem sum_fix_right {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (i : H) (f : G×H → ℕ) :
    (∑ uv : G×H, if uv.2 = i then f uv else 0) = ∑ u : G, f (u,i) := by
  rw [← (Equiv.prodComm H G).sum_comp]
  exact sum_fix_left i (fun uv : H×G => f (uv.2,uv.1))

private theorem count_construction {a b m p l ρ v : ℕ} [NeZero b] [NeZero m]
    (ha : a ≤ b) (hm : m = p*l) (hh : l = ρ+b*v)
    (hcap : b + a*ρ/b ≤ ρ)
    (hs : ∀ (z : ZMod m) (j : Fin l), Fintype.card
      {x : ZMod m // Layer p hm (x,z-x) = j} = p) :
    ∃ L : Fin (b*m) → Fin (b*m) → Fin (b*m), OMA.S_mo_194467.IsLatin L ∧
      ((b*(p*v)).choose (a*(p*v))) ^ (m*(b*b)) ≤
        (b*(p*v)+1) ^ ((m+m)*b*(b*b)) * OMA.S_mo_194467.plexCount L (a*m) := by
  let G := ZMod b
  let X := ZMod m
  let E := X × X
  let q := p*v
  let d := b*q
  let u := a*q
  let V := G × Fin q
  let Lr := Layer p hm
  let P (e : E) := ρ ≤ (Lr e).val
  have hFine (ax : Axis) (x : X) : tally (fun e => fine ax e = x ∧ P e) = d :=
    tally_bulk_fine Lr (fine ax) x (fine_layer hs ax x) hh
  have hSlot (x : X) : Fintype.card {e : E // fine .sym e = x ∧ P e} = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← tally_eq_card, hFine, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  let η (x : X) : {e : E // fine .sym e = x ∧ P e} ≃ V :=
    (Fintype.equivFinOfCardEq (hSlot x)).trans (Fintype.equivFin V).symm
  let Pattern := X → {S : Finset V // S.card = u}
  let profile : Pattern → (X → Fin (d+1)) × (X → Fin (d+1)) :=
    degreeProfile (fine .row) (fine .col) (fine .sym) P η d (fun x => ⟨hFine _ x,hFine _ x⟩)
  let sample : G → (X → Equiv.Perm V) → Pattern :=
    fun c A => mappedFamily (baseSlots ha c) A
  obtain ⟨A,hA⟩ := choose_profile sample profile (fun c x y => mappedFamily_fibers (baseSlots ha c) x y)
  let Family (c : G) := {T : Pattern // profile T = profile (sample c A)}
  let C := (ij : G×G) → Family (ij.1+ij.2)
  have hFamily (c : G) : d.choose u ^ m ≤ (d+1)^((m+m)*b) * Fintype.card (Family c) := by
    have hp : Fintype.card Pattern = d.choose u ^ m := by
      simp [Pattern, V, d, u, G, X, Fintype.card_finset_len]
    have hcp : Fintype.card (G → ((X → Fin (d+1)) × (X → Fin (d+1)))) =
        (d+1)^((m+m)*b) := by
      simp [X, G, ← pow_add, ← pow_mul]
    calc
      _ = Fintype.card Pattern := hp.symm
      _ ≤ Fintype.card (G → ((X → Fin (d+1)) × (X → Fin (d+1)))) * Nat.card (Family c) := hA c
      _ = _ := congrArg₂ Nat.mul hcp (Nat.card_eq_fintype_card (α := Family c))
  have hMany : (d.choose u) ^ (m*(b*b)) ≤ (d+1) ^ ((m+m)*b*(b*b)) * Fintype.card C := by
    rw [show (d.choose u) ^ (m*(b*b)) = ((d.choose u)^m)^(b*b) by rw [pow_mul],
      show (d+1)^((m+m)*b*(b*b)) = ((d+1)^((m+m)*b))^(b*b) by rw [pow_mul]]
    have hcard : Fintype.card (G×G) = b*b := by simp [G]
    rw [← hcard, Fintype.card_pi]
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod' (s := (Finset.univ : Finset (G×G))) (fun ij _ => hFamily (ij.1+ij.2)))
  let M (c : C) (ij : G×G) (e : E) :=
    bulkMask (fine .sym) P η (fun x => ((c ij).1 x).1) e
  let f := a*ρ/b
  let r := a*ρ%b
  let shift (e : E) : G := patchShift (Lr e)
  let reserve (e : E) (ij : G×G) : Prop := patchMask f r (Lr e) ij
  let mask (c : C) (z : E×(G×G)) := M c z.2 z.1 ∨ reserve z.1 z.2
  have hcap' : b+f ≤ ρ := hcap
  have hbρ : b ≤ ρ := (Nat.le_add_right b f).trans hcap'
  have hreserve (e : E) (ij : G×G) (h : reserve e ij) : ¬P e := by
    rcases h with h | h
    · exact fun hh => (not_lt_of_ge (hbρ.trans hh)) h.1
    · exact fun hh => (not_lt_of_ge (hcap'.trans hh)) h.2
  have hshift (e : E) (h : P e) : shift e = 0 := by
    exact if_neg (not_lt_of_ge (hbρ.trans h))
  have hM (c : C) (ij : G×G) (e : E) (h : M c ij e) : P e := h.choose
  have hI : Function.Injective (fun c : C => plexSet (mask c)) := by
    intro c c' he
    funext ij
    apply Subtype.ext
    have hT := bulk_mask_injective (fine .sym) P η
      (fun x => ((c ij).1 x).1) (fun x => ((c' ij).1 x).1)
      (by
        intro e
        have hz := Finset.ext_iff.mp he (e,ij)
        have ht : M c ij e ∨ reserve e ij ↔ M c' ij e ∨ reserve e ij := by
          simpa [plexSet, mask] using hz
        constructor
        · intro h
          exact (ht.mp (Or.inl h)).resolve_right (fun h' => hreserve _ _ h' (hM _ _ _ h))
        · intro h
          exact (ht.mpr (Or.inl h)).resolve_right (fun h' => hreserve _ _ h' (hM _ _ _ h)))
    funext x
    exact Subtype.ext (congrFun hT x)
  have hBulk (c : C) (ax : Axis) (i : G) (x : X) :
      tally (fun z : E×(G×G) => fine ax z.1 = x ∧ coarse ax (shift z.1) z.2 = i ∧ M c z.2 z.1) =
        a*d := by
    rw [bulk_lift ax i (fine ax) x shift (M c) (fun ij e h => hshift e (hM _ _ _ h))]
    have hRow (ij : G×G) :
        tally (fun e => fine .row e = x ∧ M c ij e) =
        tally (fun e => fine .row e = x ∧ bulkMask (fine .sym) P η
          (fun z => (sample (ij.1+ij.2) A z).1) e) :=
      congrArg (fun z : (X → Fin (d+1)) × (X → Fin (d+1)) => (z.1 x).val) (c ij).2
    have hCol (ij : G×G) :
        tally (fun e => fine .col e = x ∧ M c ij e) =
        tally (fun e => fine .col e = x ∧ bulkMask (fine .sym) P η
          (fun z => (sample (ij.1+ij.2) A z).1) e) :=
      congrArg (fun z : (X → Fin (d+1)) × (X → Fin (d+1)) => (z.2 x).val) (c ij).2
    cases ax with
    | row =>
      simp only [coarse, hRow]
      let g (c : G) := tally (fun e => fine .row e = x ∧ bulkMask (fine .sym) P η
        (fun z => (sample c A z).1) e)
      refine (sum_fix_left i (fun uv => g (uv.1+uv.2))).trans ?_
      exact (Equiv.sum_comp (Equiv.addLeft i) g).trans
        (bulk_balanced ha (fine .sym) (fine .row) P η A x d (hFine _ _))
    | col =>
      simp only [coarse, hCol]
      let g (c : G) := tally (fun e => fine .col e = x ∧ bulkMask (fine .sym) P η
        (fun z => (sample c A z).1) e)
      refine (sum_fix_right i (fun uv => g (uv.1+uv.2))).trans ?_
      exact (Equiv.sum_comp (Equiv.addRight i) g).trans
        (bulk_balanced ha (fine .sym) (fine .col) P η A x d (hFine _ _))
    | sym =>
      have hy (ij : G×G) : tally (fun e => fine .sym e = x ∧ M c ij e) = u :=
        (bulk_symbol (fine .sym) P η (fun y => ((c ij).1 y).1) x).trans ((c ij).1 x).2
      simp_rw [hy]
      calc
        _ = tally (fun ij : G×G => coarse .sym (0 : G) ij = i) * u := by
          unfold tally
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun ij _ => by by_cases h : coarse .sym (0:G) ij = i <;> simp [h])
        _ = _ := by rw [tally_coarse]; dsimp [u,d]; ring
  have hPatch (ax : Axis) (i : G) (x : X) :
      tally (fun z : E×(G×G) => fine ax z.1 = x ∧ coarse ax (shift z.1) z.2 = i ∧ reserve z.1 z.2) =
        p*(a*ρ) := by
    rw [lift_tally (fine ax) x (fun e ij => coarse ax (shift e) ij = i ∧ reserve e ij)]
    let H (j : Fin l) :=
      tally (fun uv : G×G => coarse ax (patchShift j) uv = i ∧ patchMask f r j uv)
    have hrL : ρ ≤ l := (Nat.le_add_right ρ (b*v)).trans hh.ge
    calc
      _ = p * ∑ j : Fin l, H j :=
        sum_regular (fun e : {e : E // fine ax e = x} => Lr e.1) H p (fine_layer hs ax x)
      _ = _ := congrArg (p * ·)
        ((patch_count (hcap'.trans hrL) (Nat.mod_lt _ (NeZero.pos b)).le ax i).trans
          (Nat.mod_add_div (a*ρ) b))
  have hK (c : C) (ax : Axis) (i : G) (x : X) :
      tally (fun z : E×(G×G) => fine ax z.1 = x ∧ coarse ax (shift z.1) z.2 = i ∧ mask c z) = a*m := by
    let T (z : E×(G×G)) := fine ax z.1 = x ∧ coarse ax (shift z.1) z.2 = i
    have he := tally_or
      (P := fun z => T z ∧ M c z.2 z.1) (Q := fun z => T z ∧ reserve z.1 z.2)
      (fun z h => hreserve z.1 z.2 h.2.2 (hM c z.2 z.1 h.1.2))
    calc
      _ = tally (fun z => T z ∧ M c z.2 z.1 ∨ T z ∧ reserve z.1 z.2) :=
        tally_congr (fun z => by simp only [T, mask, and_assoc, and_or_left])
      _ = a*d + p*(a*ρ) := he.trans (congrArg₂ (·+·)
        (by simpa only [T, and_assoc] using hBulk c ax i x)
        (by simpa only [T, and_assoc] using hPatch ax i x))
      _ = _ := by rw [hm, hh]; dsimp [d,q]; ring
  obtain ⟨M,hM,hcount⟩ := countPlex_transport (b*m) rfl shift (a*m) C mask hI hK
  exact ⟨M,hM,hMany.trans (Nat.mul_le_mul_left _ hcount)⟩

/- At an integral mean, the corresponding binomial mass is between 1/(d+1) and 1. -/

private def binomialMass (t : ℝ) (d j : ℕ) : ℝ :=
  t ^ j * (1-t) ^ (d-j) * (d.choose j : ℝ)

private noncomputable def binaryEntropy (t : ℝ) : ℝ :=
  -(t * Real.log t + (1-t) * Real.log (1-t))

private theorem mass_nonneg {t : ℝ} (ht : 0 < t) (ht' : t < 1) (d j : ℕ) :
    0 ≤ binomialMass t d j := by
  unfold binomialMass
  positivity

private theorem mass_sum (t : ℝ) (d : ℕ) :
    ∑ j ∈ Finset.range (d+1), binomialMass t d j = 1 := by
  unfold binomialMass
  rw [← add_pow]
  simp

private theorem mass_step (t : ℝ) {d j : ℕ} (hj : j < d) :
    binomialMass t d (j+1) * ((j+1 : ℕ) : ℝ) * (1-t) =
      binomialMass t d j * ((d-j : ℕ) : ℝ) * t := by
  have hh : (d.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) =
      (d.choose j : ℝ) * ((d-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq d j
  unfold binomialMass
  nth_rw 1 [show d-j = (d-(j+1))+1 by omega]
  rw [pow_succ t j, pow_succ (1-t)]
  linear_combination t ^ j * (1-t) ^ (d-(j+1)) * t * (1-t) * hh

private theorem mass_mode {t : ℝ} (ht : 0 < t) (ht' : t < 1) {d u : ℕ}
    (hu : (u : ℝ) = t*d) {j : ℕ} (hj : j ≤ d) :
    binomialMass t d j ≤ binomialMass t d u := by
  have hud : u ≤ d := by
    exact_mod_cast (show (u : ℝ) ≤ d by rw [hu]; nlinarith [show 0 ≤ (d : ℝ) by positivity])
  have step (i : ℕ) (hi : i < d) :
      (i < u → binomialMass t d i ≤ binomialMass t d (i+1)) ∧
      (u ≤ i → binomialMass t d (i+1) ≤ binomialMass t d i) := by
    let q : ℝ := ((i+1 : ℕ) : ℝ) * (1-t)
    let r : ℝ := ((d-i : ℕ) : ℝ) * t
    have hq : 0 < q := by dsimp [q]; positivity
    have he : binomialMass t d (i+1) * q = binomialMass t d i * r := by
      simpa only [q, r, mul_assoc, mul_left_comm] using mass_step t hi
    have hz : r-q = (u : ℝ) - (i : ℝ) - (1-t) := by
      dsimp [r, q]
      rw [Nat.cast_sub hi.le, Nat.cast_add, Nat.cast_one, hu]
      ring
    constructor
    · intro hiu
      have hic : (i : ℝ) + 1 ≤ u := by exact_mod_cast (Nat.succ_le_of_lt hiu)
      apply le_of_mul_le_mul_right _ hq
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg ht ht' d i)
    · intro hui
      have hic : (u : ℝ) ≤ i := by exact_mod_cast hui
      apply le_of_mul_le_mul_right _ hq
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) (mass_nonneg ht ht' d i)
  rcases le_total j u with h | h
  · have aux : ∀ v, j ≤ v → v ≤ u → binomialMass t d j ≤ binomialMass t d v := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih =>
        intro hiu
        exact (ih (by omega)).trans ((step i (by omega)).1 (by omega))
    exact aux u h le_rfl
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ((step i (by omega)).2 hi).trans (ih (by omega))

private theorem log_choose_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1) {d u : ℕ}
    (hu : (u : ℝ) = t*d) :
    Real.log (d.choose u : ℝ) ≤ (d : ℝ) * binaryEntropy t ∧
    (d : ℝ) * binaryEntropy t ≤ Real.log (d.choose u : ℝ) + Real.log (d+1 : ℝ) := by
  have hud : u ≤ d := by
    exact_mod_cast (show (u : ℝ) ≤ d by rw [hu]; nlinarith [show 0 ≤ (d : ℝ) by positivity])
  have hpos : 0 < (d.choose u : ℝ) := by exact_mod_cast Nat.choose_pos hud
  have hmass : 0 < binomialMass t d u := by unfold binomialMass; positivity
  have hlog : Real.log (binomialMass t d u) =
      Real.log (d.choose u : ℝ) - (d : ℝ) * binaryEntropy t := by
    unfold binomialMass binaryEntropy
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_sub hud, hu]
    ring
  have hle : binomialMass t d u ≤ 1 := by
    rw [← mass_sum t d]
    exact Finset.single_le_sum (f := binomialMass t d) (fun j _ => mass_nonneg ht ht' d j)
      (Finset.mem_range.2 (by omega))
  have hge : 1 ≤ (d+1 : ℝ) * binomialMass t d u := by
    conv_lhs => rw [← mass_sum t d]
    refine (Finset.sum_le_sum (fun j hj =>
      mass_mode ht ht' hu (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))).trans_eq ?_
    simp [Nat.cast_add]
  constructor
  · have := Real.log_le_log hmass hle
    rw [Real.log_one, hlog] at this
    linarith
  · have := Real.log_le_log zero_lt_one hge
    rw [Real.log_one, Real.log_mul (by positivity) hmass.ne', hlog] at this
    linarith

/- The logarithmic loss comes from the bounded reserve and the degree profiles. -/

private theorem binomial_tail {t ε : ℝ} (ht : 0 < t) (ht' : t < 1) (hε : 0 < ε)
    (b S : ℕ) :
    ∃ M : ℕ, ∀ m d u k Q : ℕ, M ≤ m → d ≤ m → m-d ≤ S →
      (u : ℝ) = t*d → (k : ℝ) = t*(b*m : ℕ) →
      (d.choose u)^(m*(b*b)) ≤ (d+1)^((m+m)*b*(b*b))*Q →
      Real.exp (-ε * ((b*m : ℕ) : ℝ)^2) *
        (((b*m)^2).choose (k*(b*m)) : ℝ) ≤ Q := by
  let H := binaryEntropy t
  have hH : 0 ≤ H := by
    have h1 := Real.log_nonpos ht.le ht'.le
    have h2 := Real.log_nonpos (by linarith : 0 ≤ 1-t) (by linarith : 1-t ≤ 1)
    exact neg_nonneg.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le h1)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h2))
  let δ := ε / (4 * (1+2*(b:ℝ)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : 2*δ*(1+2*(b:ℝ)) = ε/2 := by
    dsimp [δ]
    field_simp
    <;> ring
  have he := (Asymptotics.isLittleO_iff.1 Real.isLittleO_log_id_atTop) hδ
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.1 he
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (max x₀ (2*(S:ℝ)*H/ε)))
  refine ⟨M, fun m d u k Q hm hdm hdiff hu hk hcount => ?_⟩
  have hmb : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := (le_max_left _ _).trans (hM.le.trans hmb)
  have hxm : x₀ ≤ (m:ℝ)+1 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hM.le.trans (by linarith)))
  have hconstant : (S:ℝ)*H ≤ (ε/2)*m := by
    have hh : 2*(S:ℝ)*H/ε ≤ m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hM.le.trans hmb))
    have := (div_le_iff₀ hε).mp hh
    nlinarith
  have hlog : (1+2*(b:ℝ))*Real.log (d+1 : ℝ) ≤ (ε/2)*m := by
    have hd : (d:ℝ) ≤ m := by exact_mod_cast hdm
    have hg := hx₀ ((m:ℝ)+1) hxm
    change ‖Real.log ((m:ℝ)+1)‖ ≤ δ * ‖(m:ℝ)+1‖ at hg
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (by linarith)] at hg
    have hl : Real.log (d+1:ℝ) ≤ Real.log (m+1:ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    calc
      _ ≤ (1+2*(b:ℝ)) * (δ * (m+1)) := mul_le_mul_of_nonneg_left (hl.trans hg) (by positivity)
      _ ≤ (1+2*(b:ℝ)) * (δ * (2*m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hδ.le) (by positivity)
      _ = _ := by linear_combination (m:ℝ)*hδ'
  have hd' : (m : ℝ) - d ≤ S := by
    rw [← Nat.cast_sub hdm]
    exact_mod_cast hdiff
  have hlocal : (m:ℝ)*H - (d:ℝ)*H + (1+2*(b:ℝ))*Real.log (d+1:ℝ) ≤ ε*m := by
    have h := mul_le_mul_of_nonneg_right hd' hH
    nlinarith only [h, hlog, hconstant]
  have hud : u ≤ d := by exact_mod_cast (show (u:ℝ) ≤ d by rw [hu]; nlinarith [show 0 ≤ (d:ℝ) by positivity])
  have hQ : 0 < Q := by
    by_contra! hz
    have hh : Q = 0 := by omega
    rw [hh, mul_zero] at hcount
    exact (Nat.not_lt_zero _) ((pow_pos (Nat.choose_pos hud) _).trans_le hcount)
  have hcpos : 0 < (d.choose u : ℝ) := by exact_mod_cast Nat.choose_pos hud
  have hQc : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hcast : (d.choose u : ℝ)^(m*(b*b)) ≤ (d+1:ℝ)^((m+m)*b*(b*b))*(Q:ℝ) := by
    exact_mod_cast hcount
  have hlogs := Real.log_le_log (pow_pos hcpos _) hcast
  rw [Real.log_pow, Real.log_mul (by positivity) hQc.ne', Real.log_pow] at hlogs
  have hmiddle := (log_choose_bounds ht ht' hu).2
  have hmiddle' := mul_le_mul_of_nonneg_left hmiddle
    (show 0 ≤ (m:ℝ)*(b:ℝ)*(b:ℝ) by positivity)
  let N := b*m
  have hk' : ((k*N : ℕ):ℝ) = t*((N^2:ℕ):ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [hk]
    unfold N
    ring
  have huN : k*N ≤ N^2 := by
    exact_mod_cast (show ((k*N:ℕ):ℝ) ≤ ((N^2:ℕ):ℝ) by
      rw [hk']
      nlinarith [show 0 ≤ ((N^2:ℕ):ℝ) by positivity])
  have hglob := (log_choose_bounds ht ht' hk').1
  have hloss := mul_le_mul_of_nonneg_left hlocal (show 0 ≤ (m:ℝ)*(b:ℝ)*(b:ℝ) by positivity)
  have hineq : -ε*(N:ℝ)^2 + Real.log (((N^2).choose (k*N)) : ℝ) ≤ Real.log (Q:ℝ) := by
    change Real.log (((N^2).choose (k*N)) : ℝ) ≤ ((N^2:ℕ):ℝ)*H at hglob
    push_cast at hlogs hglob
    dsimp [N] at hglob ⊢
    push_cast at hglob ⊢
    nlinarith only [hglob, hlogs, hmiddle', hloss]
  have hchoose : 0 < ((N^2).choose (k*N) : ℝ) := by exact_mod_cast Nat.choose_pos huN
  simpa only [Real.exp_add, Real.exp_log hchoose, Real.exp_log hQc] using Real.exp_le_exp.mpr hineq

private theorem buffer_parameters {a b l : ℕ} (ha : a < b) (hl : b*b+b ≤ l) :
    ∃ ρ v : ℕ, l = ρ+b*v ∧ ρ ≤ b*b+b ∧ b+a*ρ/b ≤ ρ := by
  have hb : 0 < b := by omega
  let ρ := b*b + (l-b*b)%b
  let v := (l-b*b)/b
  have hρ : b*b ≤ ρ := by dsimp [ρ]; omega
  have hρ' : ρ ≤ b*b+b := by dsimp [ρ]; have := Nat.mod_lt (l-b*b) hb; omega
  have he : l = ρ+b*v := by
    have hh := Nat.mod_add_div (l-b*b) b
    dsimp [ρ,v]
    omega
  refine ⟨ρ,v,he,hρ',?_⟩
  have hbb : b ≤ b*b := by calc
    b = b*1 := by simp
    _ ≤ b*b := Nat.mul_le_mul_left b (by omega)
  have hbρ : b ≤ ρ := hbb.trans hρ
  have hmul : a*ρ ≤ (b-1)*ρ := Nat.mul_le_mul_right ρ (by omega)
  rw [Nat.sub_mul, one_mul] at hmul
  have hle : a*ρ ≤ b*(ρ-b) := by
    rw [Nat.mul_sub]
    omega
  have hdiv : a*ρ/b ≤ ρ-b := by
    exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hle)
  omega

/- Use the reduced denominator for every eligible order and handle density one directly. -/

private theorem full_plex {n : ℕ} (hn : 0 < n) :
    ∃ L : Fin n → Fin n → Fin n, OMA.S_mo_194467.IsLatin L ∧ 1 ≤ OMA.S_mo_194467.plexCount L n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let L (i j : Fin n) := e.symm (e i + e j)
  have hL : OMA.S_mo_194467.IsLatin L := by
    constructor
    · intro i
      exact ((e.trans (Equiv.addLeft (e i))).trans e.symm).bijective
    · intro j
      exact ((e.trans (Equiv.addRight (e j))).trans e.symm).bijective
  have hcount (a : Axis) (i : Fin n) :
      tally (fun ij : Fin n×Fin n =>
        (match a with | .row => ij.1 | .col => ij.2 | .sym => L ij.1 ij.2) = i) = n := by
    refine (tally_equiv (e.prodCongr e)
      (Q := fun z => coarse a (0 : ZMod n) z = e i) ?_).trans (tally_coarse a 0 (e i))
    intro ij
    cases a with
    | row => exact e.injective.eq_iff.symm
    | col => exact e.injective.eq_iff.symm
    | sym =>
      change e.symm (e ij.1 + e ij.2) = i ↔ e ij.1 + e ij.2 + 0 = e i
      rw [add_zero]
      exact e.symm_apply_eq
  have hp : OMA.S_mo_194467.IsPlex L n Finset.univ := by
    have hw (a : Axis) (i : Fin n) :
        (Finset.univ.filter (fun ij : Fin n×Fin n =>
          (match a with | .row => ij.1 | .col => ij.2 | .sym => L ij.1 ij.2) = i)).card = n := by
      let P (ij : Fin n×Fin n) := (match a with | .row => ij.1 | .col => ij.2 | .sym => L ij.1 ij.2) = i
      exact (tally_subset (Finset.univ.filter P)).symm.trans
        ((tally_congr (Q := P) (fun _ => by simp)).trans (hcount a i))
    exact ⟨hw .row,hw .col,hw .sym⟩
  exact ⟨L,hL,Finset.card_pos.mpr ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩⟩

private theorem density_parameters {t : ℝ} (ht' : t < 1)
    (h : ∃ n k : ℕ, 0 < n ∧ (k:ℝ) = t*n) :
    ∃ a b : ℕ, a < b ∧ (a : ℝ) = t*b ∧
      ∀ n k : ℕ, (k : ℝ) = t*n → ∃ m : ℕ, n = b*m ∧ k = a*m := by
  obtain ⟨n₀,k₀,hn₀,hk₀⟩ := h
  let g := Nat.gcd k₀ n₀
  let a := k₀/g
  let b := n₀/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn₀
  have ha' : a*g = k₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb' : b*g = n₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := congrArg (·*g) hz
    rw [hb',zero_mul] at hh
    exact hn₀.ne' hh
  have hcop : b.Coprime a := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hc : (a : ℝ) = t*b := by
    apply mul_right_cancel₀ (show (g:ℝ) ≠ 0 by positivity)
    have hA : (a:ℝ)*(g:ℝ) = k₀ := by exact_mod_cast ha'
    have hB : (b:ℝ)*(g:ℝ) = n₀ := by exact_mod_cast hb'
    rw [hA, mul_assoc, hB, hk₀]
  have hab : a < b := by
    exact_mod_cast (show (a:ℝ) < b by rw [hc]; nlinarith [show 0 < (b:ℝ) by positivity])
  refine ⟨a,b,hab,hc,fun n k hk => ?_⟩
  have he : (k:ℝ)*(b:ℝ) = (a:ℝ)*(n:ℝ) := by rw [hc,hk]; ring
  have he' : k*b = a*n := by exact_mod_cast he
  have hd : b ∣ n := hcop.dvd_of_dvd_mul_left (he' ▸ dvd_mul_left b k)
  obtain ⟨m,rfl⟩ := hd
  refine ⟨m,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hb
  calc
    k*b = a*(b*m) := he'
    _ = (a*m)*b := by ring

private theorem factor_layers {m : ℕ} [NeZero m] :
    ∃ p l : ℕ, ∃ hm : m = p*l, p ≤ 2 ∧
      ∀ (z : ZMod m) (j : Fin l), Fintype.card
        {x : ZMod m // Layer p hm (x,z-x) = j} = p := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨l,hl⟩ := he
    have hh : m = 2*l := by omega
    clear hl
    subst m
    exact ⟨2,l,rfl,le_rfl,layer_sym_even⟩
  · exact ⟨1,m,(one_mul m).symm,by decide,layer_sym_odd ho⟩

private theorem main_bound :
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n →
      (k : ℝ) = t * n → ∃ L : Fin n → Fin n → Fin n, OMA.S_mo_194467.IsLatin L ∧
        Real.exp (-ε * (n : ℝ) ^ 2) * ((n ^ 2).choose (k * n) : ℝ) ≤
          (OMA.S_mo_194467.plexCount L k : ℝ) := by
  intro t ht ht' ε hε
  rcases lt_or_eq_of_le ht' with hstrict | rfl
  · by_cases hex : ∃ n k : ℕ, 0 < n ∧ (k : ℝ) = t*n
    · obtain ⟨a,b,hab,htab,hd⟩ := density_parameters hstrict hex
      have hb : 0 < b := by omega
      letI : NeZero b := ⟨hb.ne'⟩
      let S := b*b+b
      obtain ⟨M,hM⟩ := binomial_tail ht hstrict hε b (2*S)
      refine ⟨b*(max M (2*S)), fun n k hn hk => ?_⟩
      obtain ⟨m,rfl,rfl⟩ := hd n k hk
      have hm : max M (2*S) ≤ m := Nat.le_of_mul_le_mul_left hn hb
      have hS : 0 < S := by dsimp [S]; omega
      have hm0 : 0 < m := lt_of_lt_of_le (by omega : 0 < 2*S) ((le_max_right _ _).trans hm)
      letI : NeZero m := ⟨hm0.ne'⟩
      obtain ⟨p,l,hml,hp,hs⟩ := factor_layers (m := m)
      have hl : S ≤ l := by
        have hh := Nat.mul_le_mul_right l hp
        have hml' : 2*S ≤ m := (le_max_right _ _).trans hm
        omega
      obtain ⟨ρ,v,hlv,hρ,hcap⟩ := buffer_parameters hab hl
      obtain ⟨L,hLatin,hcount⟩ := count_construction hab.le hml hlv hcap hs
      refine ⟨L,hLatin,?_⟩
      have hsplit : m = p*ρ + b*(p*v) := by rw [hml,hlv]; ring
      have hd : b*(p*v) ≤ m := by omega
      have hdiff : m-b*(p*v) ≤ 2*S := by
        have hh := Nat.mul_le_mul_right ρ hp
        omega
      have hu : ((a*(p*v):ℕ):ℝ) = t*((b*(p*v):ℕ):ℝ) := by
        push_cast
        rw [htab]
        ring
      exact hM m _ _ _ _ ((le_max_left _ _).trans hm) hd hdiff hu hk hcount
    · exact ⟨1, fun n k hn hk => (hex ⟨n,k,hn,hk⟩).elim⟩
  · refine ⟨1, fun n k hn hk => ?_⟩
    have he : k = n := by exact_mod_cast (by simpa only [one_mul] using hk : (k:ℝ) = n)
    subst k
    obtain ⟨L,hL,hP⟩ := full_plex hn
    refine ⟨L,hL,?_⟩
    have he' : Real.exp (-ε * (n:ℝ)^2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [pow_two n, Nat.choose_self, Nat.cast_one, mul_one]
    exact he'.trans (by exact_mod_cast hP)

end OMA.Mo194467

theorem OMA.solution : type_of% @OMA.S_mo_194467.main := by
  exact OMA.Mo194467.main_bound
