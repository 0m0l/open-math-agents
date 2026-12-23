import OMAStatements.S_mo_146490
import Mathlib

-- Problem: mo-146490
-- Upstream: https://mathoverflow.net/questions/146490
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P146490
open OMA.S_mo_146490

section grp
variable {A B : Type} (G : AbGrp A) (H : AbGrp B)

theorem add_zero (x : A) : G.add x G.zero = x := by rw [G.add_comm, G.zero_add]

theorem cancel {x y z : A} (h : G.add x y = G.add x z) : y = z := by
  have h2 := congrArg (G.add (G.neg x)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h2
  exact h2

theorem eq_of_sub {x y : A} (h : G.add x (G.neg y) = G.zero) : x = y := by
  apply cancel G (x := G.neg y)
  rw [G.add_left_neg, G.add_comm, h]

theorem add4 (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d]

theorem ns_zero (n : Nat) : nsmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show G.add (nsmul G n G.zero) G.zero = _; rw [ih, G.zero_add]

theorem ns_add (a b : Nat) (x : A) :
    nsmul G (a + b) x = G.add (nsmul G a x) (nsmul G b x) := by
  induction b with
  | zero => exact (add_zero G _).symm
  | succ b ih =>
    show G.add (nsmul G (a + b) x) x = G.add _ (G.add (nsmul G b x) x)
    rw [ih, G.add_assoc]

theorem ns_mul (a b : Nat) (x : A) : nsmul G (a * b) x = nsmul G a (nsmul G b x) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul, ns_add, ih]; rfl

theorem ns_distrib (n : Nat) (x y : A) :
    nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y) := by
  induction n with
  | zero => exact (G.zero_add _).symm
  | succ n ih =>
    show G.add (nsmul G n (G.add x y)) (G.add x y) =
      G.add (G.add (nsmul G n x) x) (G.add (nsmul G n y) y)
    rw [ih, add4]

theorem ns_kill {n : Nat} (m : Nat) {x : A} (h : nsmul G n x = G.zero) :
    nsmul G (m * n) x = G.zero := by rw [ns_mul, h, ns_zero]

theorem tors_zero : IsTorsion G G.zero := ⟨1, Nat.zero_lt_one, ns_zero G 1⟩

theorem tors_add {x y : A} (hx : IsTorsion G x) (hy : IsTorsion G y) :
    IsTorsion G (G.add x y) := by
  obtain ⟨n, hn, h⟩ := hx
  obtain ⟨m, hm, h'⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [ns_distrib, ns_kill G m h, Nat.mul_comm, ns_kill G n h', G.zero_add]

theorem tors_neg {x : A} (hx : IsTorsion G x) : IsTorsion G (G.neg x) := by
  obtain ⟨n, hn, h⟩ := hx
  refine ⟨n, hn, ?_⟩
  have h2 := ns_distrib G n (G.neg x) x
  rw [G.add_left_neg, ns_zero, h, add_zero] at h2
  exact h2.symm

variable {G H}

theorem hom_zero {f : A → B} (hf : IsAbHom G H f) : f G.zero = H.zero := by
  apply cancel H (x := f G.zero)
  rw [← hf, G.zero_add, add_zero]

theorem hom_neg {f : A → B} (hf : IsAbHom G H f) (x : A) : f (G.neg x) = H.neg (f x) := by
  apply cancel H (x := f x)
  rw [← hf, G.add_comm, G.add_left_neg, hom_zero hf, H.add_comm, H.add_left_neg]

theorem hom_ns {f : A → B} (hf : IsAbHom G H f) (n : Nat) (x : A) :
    f (nsmul G n x) = nsmul H n (f x) := by
  induction n with
  | zero => exact hom_zero hf
  | succ n ih =>
    show f (G.add (nsmul G n x) x) = H.add (nsmul H n (f x)) (f x)
    rw [hf, ih]

variable (G)

theorem rel_tors {a b : A} {k l : Nat} (hl : 0 < l) (hk : 0 < k) {u : Nat}
    (h : nsmul G (k * u) a = nsmul G (k * l) b) (ha : IsTorsion G a) : IsTorsion G b := by
  obtain ⟨n, hn, h0⟩ := ha
  refine ⟨n * (k * l), Nat.mul_pos hn (Nat.mul_pos hk hl), ?_⟩
  rw [ns_mul, ← h, ← ns_mul, Nat.mul_comm, ns_kill G _ h0]

def torsQ : TensorQ G → Prop :=
  Quot.lift (fun p => IsTorsion G p.1) (by
    rintro p q ⟨k, hk, h⟩
    exact propext ⟨rel_tors G p.2.property hk h, rel_tors G q.2.property hk h.symm⟩)

theorem tq (a : A) : toTensorQ G a = tensorQZero G ↔ IsTorsion G a := by
  constructor
  · intro h
    have h2 : torsQ G (toTensorQ G a) = torsQ G (tensorQZero G) := congrArg _ h
    exact h2.mpr (tors_zero G)
  · rintro ⟨n, hn, h⟩
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    show nsmul G (n * 1) a = nsmul G (n * 1) G.zero
    rw [Nat.mul_one, h, ns_zero]

theorem tq_all (h : ∀ a, IsTorsion G a) (q : TensorQ G) : q = tensorQZero G := by
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨a, d⟩ := p
    obtain ⟨n, hn, h0⟩ := h a
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    show nsmul G (n * 1) a = nsmul G (n * d.val) G.zero
    rw [Nat.mul_one, h0, ns_zero]

end grp

theorem qv_tf {V : Type} (Q : QVecSpace V) {v : V} (h : IsTorsion Q.toAbGrp v) :
    v = Q.zero := by
  obtain ⟨n, hn, h⟩ := h
  rw [← Q.divNat_nsmul n hn v, h]
  have h2 := Q.divNat_nsmul n hn Q.zero
  rw [ns_zero] at h2
  exact h2

theorem ch_iff (D : ExpHodgeData) (L : D.Pic) :
    IsCH1Zero D L ↔ IsTorsion D.gH2Z (D.c1 L) := tq _ _

def grpCH (D : ExpHodgeData) : AbGrp (CH1Zero D) where
  zero := ⟨D.gPic.zero, (ch_iff D _).2 (by rw [hom_zero D.c1_hom]; exact tors_zero _)⟩
  add x y := ⟨D.gPic.add x.val y.val, (ch_iff D _).2 (by
    rw [D.c1_hom]; exact tors_add _ ((ch_iff D _).1 x.property) ((ch_iff D _).1 y.property))⟩
  neg x := ⟨D.gPic.neg x.val, (ch_iff D _).2 (by
    rw [hom_neg D.c1_hom]; exact tors_neg _ ((ch_iff D _).1 x.property))⟩
  add_assoc x y z := Subtype.ext (D.gPic.add_assoc _ _ _)
  add_comm x y := Subtype.ext (D.gPic.add_comm _ _)
  zero_add x := Subtype.ext (D.gPic.zero_add _)
  add_left_neg x := Subtype.ext (D.gPic.add_left_neg _)

theorem grpCH_is (D : ExpHodgeData) : IsCH1ZeroGrp D (grpCH D) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem grpCH_ns (D : ExpHodgeData) (n : Nat) (x : CH1Zero D) :
    (nsmul (grpCH D) n x).val = nsmul D.gPic n x.val :=
  hom_ns (G := grpCH D) (H := D.gPic) (f := fun x => x.val) (fun _ _ => rfl) n x

theorem pic0 (D : ExpHodgeData) (h : H1CVanishes D) (L : D.Pic)
    (hL : D.c1 L = D.gH2Z.zero) : L = D.gPic.zero := by
  obtain ⟨a, ha⟩ := (D.exact_Pic L).1 hL
  rw [← ha, h.2 a]
  exact hom_zero D.exp_hom

theorem c1_inj (D : ExpHodgeData) (h : H1CVanishes D) (L1 L2 : D.Pic)
    (hL : D.c1 L1 = D.c1 L2) : L1 = L2 := by
  apply eq_of_sub D.gPic
  apply pic0 D h
  rw [D.c1_hom, hom_neg D.c1_hom, hL, D.gH2Z.add_comm, D.gH2Z.add_left_neg]

theorem c1_surj (D : ExpHodgeData) (y : D.H2Z) (hy : IsTorsion D.gH2Z y) :
    ∃ L, D.c1 L = y := by
  apply (D.exact_H2Z y).1
  apply qv_tf D.gH2O
  obtain ⟨n, hn, h⟩ := hy
  exact ⟨n, hn, by rw [← hom_ns D.j_hom, h, hom_zero D.j_hom]⟩

theorem grpCH_tors (D : ExpHodgeData) (h : H1CVanishes D) (x : CH1Zero D) :
    IsTorsion (grpCH D) x := by
  obtain ⟨n, hn, h0⟩ := (ch_iff D _).1 x.property
  refine ⟨n, hn, Subtype.ext ?_⟩
  rw [grpCH_ns]
  apply pic0 D h
  rw [hom_ns D.c1_hom, h0]

def cyc (m : Nat) (hm : 0 < m) : AbGrp (Fin m) where
  zero := ⟨0, hm⟩
  add x y := ⟨(x.val + y.val) % m, Nat.mod_lt _ hm⟩
  neg x := ⟨(m - x.val) % m, Nat.mod_lt _ hm⟩
  add_assoc x y z := Fin.ext (by
    show ((x.val + y.val) % m + z.val) % m = (x.val + (y.val + z.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm x y := Fin.ext (by
    show (x.val + y.val) % m = (y.val + x.val) % m
    rw [Nat.add_comm])
  zero_add x := Fin.ext (by
    show (0 + x.val) % m = x.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt])
  add_left_neg x := Fin.ext (by
    show ((m - x.val) % m + x.val) % m = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt x.isLt), Nat.mod_self])

theorem cyc_ns (m : Nat) (hm : 0 < m) (h1 : 1 < m) (k : Nat) :
    (nsmul (cyc m hm) k ⟨1, h1⟩).val = k % m := by
  induction k with
  | zero => exact (Nat.zero_mod m).symm
  | succ k ih =>
    show ((nsmul (cyc m hm) k ⟨1, h1⟩).val + 1) % m = (k + 1) % m
    rw [ih, Nat.mod_add_mod]

def triv : QVecSpace Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  divNat _ _ _ := ()
  nsmul_divNat _ _ _ := rfl
  divNat_nsmul _ _ _ := rfl

def ex (m : Nat) (hm : 0 < m) : ExpHodgeData where
  H10 := Unit
  H1O := Unit
  H1Z := Unit
  Pic := Fin m
  H2Z := Fin m
  H2O := Unit
  gH10 := triv
  gH1O := triv
  gH1Z := triv.toAbGrp
  gPic := cyc m hm
  gH2Z := cyc m hm
  gH2O := triv
  iota := id
  expMap _ := (cyc m hm).zero
  c1 := id
  jMap _ := ()
  iota_hom _ _ := rfl
  exp_hom _ _ := ((cyc m hm).zero_add _).symm
  c1_hom _ _ := rfl
  j_hom _ _ := rfl
  exact_Pic _ := ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  exact_H2Z b := ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

theorem ex_van (m : Nat) (hm : 0 < m) : H1CVanishes (ex m hm) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end P146490

open P146490 OMA.S_mo_146490 in
theorem OMA.solution : type_of% @OMA.S_mo_146490.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A G
    exact ⟨tq G, fun h a => (tq G a).1 (h _), tq_all G⟩
  · intro D h
    refine ⟨?_, c1_inj D h, pic0 D h⟩
    intro z
    induction z using Quot.ind with
    | mk b => rw [h.2 b]; rfl
  · intro D h
    refine ⟨grpCH D, fun x => ⟨D.c1 x.val, (ch_iff D _).1 x.property⟩, grpCH_is D,
      fun _ => rfl, ?_, ?_, grpCH_tors D h, tq_all _ (grpCH_tors D h)⟩
    · intro x y hxy
      exact Subtype.ext (c1_inj D h _ _ (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨L, hL⟩ := c1_surj D y hy
      exact ⟨⟨L, (ch_iff D L).2 (hL.symm ▸ hy)⟩, Subtype.ext hL⟩
  · intro D h
    constructor
    · intro H x hx
      obtain ⟨L, hL⟩ := c1_surj D x hx
      rw [← hL, H L ((ch_iff D L).2 (hL.symm ▸ hx))]
      exact hom_zero D.c1_hom
    · intro H L hL
      exact pic0 D h L (H _ ((ch_iff D L).1 hL))
  · intro m hm
    have h0 : 0 < m := by omega
    have h1 : 1 < m := by omega
    have key := cyc_ns m h0 h1
    refine ⟨ex m h0, grpCH _, ⟨(⟨1, h1⟩ : Fin m), (ch_iff (ex m h0) _).2 ⟨m, h0, ?_⟩⟩,
      ex_van m h0, grpCH_is _, ?_, ?_, ?_, tq_all _ (grpCH_tors _ (ex_van m h0))⟩
    · exact Fin.ext ((key m).trans (Nat.mod_self m))
    · intro h
      exact absurd (congrArg Fin.val h) Nat.one_ne_zero
    · apply Subtype.ext
      refine (grpCH_ns (ex m h0) m _).trans ?_
      exact Fin.ext ((key m).trans (Nat.mod_self m))
    · intro k hk hkm h
      have h2 := (grpCH_ns (ex m h0) k _).symm.trans (congrArg Subtype.val h)
      have h3 : k % m = 0 := (key k).symm.trans (congrArg Fin.val h2)
      rw [Nat.mod_eq_of_lt hkm] at h3
      omega
